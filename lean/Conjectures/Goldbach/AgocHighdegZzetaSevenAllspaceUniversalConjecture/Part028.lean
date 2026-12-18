import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part026
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part027
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part020
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part011
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024

-- WindowScreen
section
open Finset NumberField CMGold Filter Real
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace Seven
noncomputable section
namespace Window
open WedgeGrid ConeSelection

variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
  {r m h n T M Y : ℕ} [NeZero r] {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

omit [Fintype Ω] [Nonempty Ω] [DecidableEq E] [NeZero r] in
lemma move_map {G : Type*} [AddCommGroup G] (φ : O →+ G) (U : E → Ω → O) (x : Batch r Ω) :
    φ ∘ move U x = move (fun e i => φ (U e i)) x := by
  funext v
  simp only [Function.comp_apply,move,locate,map_sum,map_nsmul,sample]

omit [Fintype Ω] [Nonempty Ω] [DecidableEq E] [NeZero r] in
lemma move_subgroup (Λ : AddSubgroup O) (U : E → Ω → O) (hU : ∀ e i, U e i ∈ Λ)
    (x : Batch r Ω) (v : Stage E r) : move U x v ∈ Λ :=
  Λ.sum_mem (fun j _ => Λ.nsmul_mem (hU j.1 (batchAt x j.2)) _)

lemma sum_height {ι : Type*} (s : Finset ι) (f : ι → O) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (ht_add_le _ _).trans (add_le_add le_rfl ih)

omit [Fintype Ω] [Nonempty Ω] [DecidableEq E] in
lemma move_height (U : E → Ω → O) (hr : 100 ≤ (r:ℝ))
    (hE : (Fintype.card E:ℝ) ≤ 36) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ e i, ht (U e i) ≤ B) (x : Batch r Ω) (v : Stage E r) :
    ht (move U x v) ≤ (r:ℝ)^126 * B := by
  have hterm (j : E × SampleIndex r) (_ : j ∈ univ) :
      ht ((v j).val • sample U x j.1 j.2) ≤ (r:ℝ)^100 * B := by
    have hh := ht_zsmul ((v j).val:ℤ) (sample U x j.1 j.2)
    simp only [natCast_zsmul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at hh
    rw [hh]
    exact mul_le_mul (by exact_mod_cast (ZMod.val_lt (v j)).le)
      (hU _ _) (ht_nonneg _) (by positivity)
  refine (sum_height _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (Fintype.card E:ℝ) ≤ r by linarith) (by positivity))
    (by positivity)).trans_eq ?_
  simp only [SampleIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  ring

omit [Fintype Ω] [Nonempty Ω] [DecidableEq E] [NeZero r] in
lemma residue_hit (q : ConeSelection m z ε δ c C T h S)
    (U : E → Ω → O) (x : Batch r Ω) (j : Fin 6) (P : Ideal O) (b : SelField P) :
    Screen.weight (Screen.hit (q.stencil (move U x) j) P b) =
      Matrix.diagonal (fun v : Stage E r => ((if -b - selRes P (shiftedPosition z q.b₀ j) =
        locate (sample (fun e i => selRes P (U e i)) x) v then (1:ℝ) else 0):ℂ)) := by
  have hm (v : Stage E r) : selRes P (move U x v) =
      locate (sample (fun e i => selRes P (U e i)) x) v :=
    congrFun (move_map (selRes P).toAddMonoidHom U x) v
  unfold Screen.weight
  congr 1
  funext v
  have he : b = q.stencil (move U x) j v P ↔
      -b - selRes P (shiftedPosition z q.b₀ j) =
        locate (sample (fun e i => selRes P (U e i)) x) v := by
    rw [stencil,map_add,hm,sub_eq_iff_eq_add,neg_eq_iff_eq_neg]
  simp only [Screen.hit,he]
  split <;> simp

def Prepared (q : ConeSelection m z ε δ c C T h S) (n : ℕ) [Fintype (Γ n)]
    (t : ℝ) (r : ℕ) (H : ℝ) (g : Γ n → ℂ) : Prop :=
  let M := totalMass (q.F n)
  let p := q.density
  ∃ g' : Γ n → ℂ,
    (∀ x ∉ q.selCenters (inner t) n, ∀ a ∈ q.lattice, ht a ≤ (inner t:ℝ)/2 →
      g' (x + gridMap n a) = 0) ∧
    (∑ x,‖g x‖^2) ≤ H*M*p ∧
    (∑ x,‖g x-g' x‖^2) ≤ H*M*p/(r:ℝ)^20 ∧
    (∑ x,‖g' x‖^4) ≤ exp ((r:ℝ)^400)*H^2*M*p^3

set_option maxHeartbeats 700000 in
theorem screen_ready (q : ConeSelection m z ε δ c C T h S) [Fintype (Γ n)] {θ H : ℝ}
    (U : E → Ω → O) (f : Γ n → ℂ) (A : Finset (Ideal O))
    (hr : 20000 ≤ (r:ℝ)) (hc : collisionCost 20000 ≤ r) (hE : (Fintype.card E:ℝ) ≤ 36)
    (hθ : 1/(r:ℝ) ≤ θ) (hθ' : 1 ≤ θ^10*r)
    (hf : ∀ χ, fiberFourier f χ ≠ 0 →
      ∃ e, 2*θ ≤ ‖fiberMultiplier (fun i => gridMap n (U e i)) χ‖)
    (hA : (A.card:ℝ)*Fintype.card E ≤ exp r)
    (hg : ∀ p ∈ A, ∀ e b, prob (fun x => selRes p (U e x) = b) ≤ 1/(r:ℝ)^40026)
    (hU : ∀ e i, U e i ∈ q.lattice) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ e i, ht (U e i) ≤ B) (ht' : (r:ℝ)^126 * B ≤ (inner t:ℝ)/2)
    (hp : Prepared q n t r H f) (j : Fin 6) :
    q.ScreenTest n t r j A H f := by
  let F (p : Ideal O) := SelField p
  let G (p : Ideal O) (e : E) (i : Ω) := selRes p (U e i)
  obtain ⟨x,hx,hx'⟩ := choose_batch (fun e i => gridMap n (U e i))
    f A F G hr hE hθ hf hA hg
  obtain ⟨g',hs,hg₁,hg₂,hg₄⟩ := hp
  have hu (v : Stage E r) : ht (move U x v) ≤ (inner t:ℝ)/2 :=
    (move_height U (by linarith) hE hB hh x v).trans ht'
  refine ⟨Stage E r,inferInstance,inferInstance,inferInstance,move U x,project E r 20000 θ,
    g',synth_contract _ _,?_,count_budget (by linarith) hE,?_,?_,hg₁,hg₂,hg₄,?_⟩
  · intro P hP b
    rw [residue_hit]
    exact project_good _ (lt_of_lt_of_le (by positivity) hθ) (G P) x (hx P hP)
      (collision_budget (by linarith) hc hθ') (by linarith) _
  · intro v
    linarith [hu v,Nat.cast_nonneg (α:=ℝ) (inner t)]
  · exact fun y hy v => hs y hy _ (move_subgroup q.lattice U hU x v) (hu v)
  · rw [move_map]
    exact hx'

abbrev Direction := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}

lemma direction_card : (Fintype.card Direction:ℝ) ≤ 36 := by
  have hh := Fintype.card_subtype_le (fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)
  rw [Fintype.card_prod,Fintype.card_fin] at hh
  exact_mod_cast hh

def label (m T : ℕ) (z : O) (e : Direction) (i : unitSquare m T) :=
  displacement z (positions realPeriod) e.val.1 e.val.2 (unitScale m i.val : O)

lemma unit_nonempty (m T : ℕ) : Nonempty (↑(unitSquare m T)) := by
  have h : 0 < (unitSquare m T).card := by rw [unitSquare_card]; positivity
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨⟨x,hx⟩⟩

lemma edge_eq {G : Type*} [AddCommGroup G] (φ : O →+ G) (hm : 0 < m)
    (T : ℕ) (z : O) (e : Direction) (χ : AddChar G ℂ) :
    fiberMultiplier (fun i => φ (label m T z e i)) χ =
      edgeSymbol φ z (positions realPeriod) (unitPool m T) χ e.val.1 e.val.2 := by
  rw [fiberMultiplier,edgeSymbol,Fintype.expect_eq_sum_div_card,expect_eq_sum_div_card,
    unitPool_card hm,Fintype.card_coe]
  unfold unitPool
  rw [sum_image (fun _ _ _ _ h => unitScale_injective hm (Units.ext h))]
  exact congrArg (fun z:ℂ => z/(unitSquare m T).card)
    (sum_finset_coe (fun i => χ (φ (displacement z (positions realPeriod)
      e.val.1 e.val.2 (unitScale m i:O)))) (unitSquare m T))

lemma label_prob {P : Ideal O} (hz : z ≠ 0) (hY : nrm z ≤ Y)
    (hp : Prime P) (hn : P ∉ frozenFactors (freezeStep Y)) (hg : ¬slowCycles Y P)
    (e : Direction) (b : SelField P) :
    prob (fun i => selRes P (label (freezeStep Y) T z e i) = b) ≤
      exp (-sqrt (log (Ideal.absNorm P))) + 1/((unitRadius (freezeStep Y) T:ℝ)+1) := by
  let m := freezeStep Y
  let U := unitSquare m T
  let cls (i : U) := selRes P (label m T z e i) = b
  by_cases h : ∃ i : U, cls i
  · obtain ⟨j,hj⟩ := h
    let d (i : ℤ × ℤ) := Ideal.Quotient.mk P (unitScale m i:O)
    have h₁ (i : U) (hi : cls i) : d i.val = d j.val := by
      have h₂ := (selRes_eq hp _ _).mp (hi.trans hj.symm)
      have h₃ : z * ((positions realPeriod e.val.2 - positions realPeriod e.val.1) *
          ((unitScale m i.val:O) - (unitScale m j.val:O))) ∈ P := by
        convert h₂ using 1
        unfold label displacement
        ring
      have h₄ := ((Ideal.isPrime_of_prime hp).mem_or_mem h₃).resolve_left
        (fun h => hn (frozenFactor_of_mem hz hY hp h))
      obtain ⟨u,hu⟩ := positions_units realPeriod period_equation _ _ e.property
      rw [← hu] at h₄
      exact Ideal.Quotient.eq.mpr (by simpa using P.mul_mem_left (↑u⁻¹ : O) h₄)
    refine (prob_mono (q:=fun i : U => d i.val = d j.val) h₁).trans ?_
    have h₅ := unitIndices_good hp hn hg (unitRadius m T) (d j.val)
    rw [prob,Fintype.expect_eq_sum_div_card,Fintype.card_coe]
    rw [expect_eq_sum_div_card] at h₅
    refine (le_of_eq ?_).trans h₅
    exact congrArg (fun z:ℝ => z/U.card)
      (sum_finset_coe (fun i => if d i = d j.val then (1:ℝ) else 0) U)
  push Not at h
  change prob cls ≤ _
  simp only [prob,ite_eq_right (h _),expect_const_zero]
  positivity

theorem label_height (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ e i, ht (label m (scaleT t) z e i) ≤ exp (0.002*t^100) := by
  let a := positions realPeriod
  let f := fun p : Fin 6 × Fin 6 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.001)
  filter_upwards [scaleT_log,(tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop B),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ))]
    with t hT hz ht' e i
  let W := exp (0.001*t^100)
  have hw : 0 < W := exp_pos _
  have hw' : 1 ≤ W := one_le_exp (by linarith)
  have hle : 2 * geoConst K * ‖emb (z*(a e.val.2-a e.val.1))‖ ≤ W :=
    (hB (Set.mem_range_self e.val)).trans hz
  have hU : ‖emb (unitScale m i.val : O)‖ ≤ W := by
    refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun σ =>
      (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ i.property) σ.embedding).trans ?_
    exact exp_le_exp.mpr (by linarith only [hT.2.2,ht'])
  have h' : ‖emb ((unitScale m i.val : O) - 1)‖ ≤ 2*W := by
    rw [emb_sub, emb_one]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  refine (ht_le_norm_emb _).trans ?_
  rw [label,displacement,emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  refine le_trans (le_of_eq (by unfold a; ring)) ((mul_le_mul_of_nonneg_right hle hw.le).trans ?_)
  unfold W
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem radius_budget (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop, ∀ {r : ℕ}, 100 ≤ (r:ℝ) → (r:ℝ)^2400 ≤ t →
      (r:ℝ)^126 * exp (0.002*t^100) ≤ (inner t:ℝ)/2 ∧
      1/((unitRadius m (scaleT t):ℝ)+1) ≤ 1/(2*(r:ℝ)^40026) := by
  filter_upwards [scaleT_card hm,small_power 1,eventually_ge_atTop (2:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ)),
    (tendsto_pow_atTop (by decide : 83 ≠ 0)).eventually
      (eventually_ge_atTop (4*unitIndexCost m))] with t hT hw ht ht' hz r hr hrt
  have h₁ : (1:ℝ) ≤ r := by linarith
  have ht₁ : (1:ℝ) ≤ t := by linarith
  constructor
  · have h₂ : (r:ℝ)^126 ≤ exp (0.001*t^100) := by
      rw [pow_one] at hw
      exact (pow_le_pow_right₀ h₁ (by decide : 126 ≤ 2400)).trans (hrt.trans hw.2)
    rw [le_div_iff₀' (by norm_num)]
    have h₃ : (2:ℝ) ≤ exp (0.001*t^100) := by linarith [add_one_le_exp (0.001*t^100)]
    refine (mul_le_mul h₃ (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add]
    exact slide_floor (by linarith) (by linarith)
  have h₂ : (r:ℝ)^40026 ≤ t^17 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hrt 17)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by decide)
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hh := hT.1
  rw [unitSquare_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    sqrt_sq (by positivity)] at hh
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_trans ?_ hh)
  have hpos := unitIndexCost_pos hm
  apply (le_div_iff₀ (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hz (show 0 ≤ t^17 by positivity) using 1 <;> ring

def OnEdges (n m T : ℕ) [Fintype (Γ n)] (z : O) (θ : ℝ) (f : Γ n → ℂ) : Prop :=
  ∀ χ, fiberFourier f χ ≠ 0 → ∃ i j, i ≠ j ∧
    2*θ ≤ ‖edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m T) χ i j‖

set_option maxHeartbeats 700000 in
theorem unit_screen (hz : z ≠ 0) (hY : nrm z ≤ Y) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε δ c C : ℝ} {S : Finset ℕ} {h n M r : ℕ}
      [Fintype (Γ n)] (q : ConeSelection (freezeStep Y) z ε δ c C (scaleT t) h S)
      {A : Finset (Ideal O)} {θ H : ℝ} (j : Fin 6) (f : Γ n → ℂ),
      20000 ≤ (r:ℝ) → collisionCost 20000 ≤ r → (r:ℝ)^2400 ≤ t →
      1/(r:ℝ) ≤ θ → 1 ≤ θ^10*r →
      A ⊆ q.selGood M → (A.card:ℝ)*36 ≤ exp r →
      (∀ P ∈ A, exp (-sqrt (log (Ideal.absNorm P))) ≤ 1/(2*(r:ℝ)^40026)) →
      OnEdges n (freezeStep Y) (scaleT t) z θ f → Prepared q n t r H f →
      q.ScreenTest n t r j A H f := by
  have hm := freezeStep_pos Y
  filter_upwards [radius_budget hm,label_height hm z]
    with t hrad hlabel ε δ c C S h n M r inst q A θ H j f hr hc hrt hθ hθ' ha hA hg hf hp
  have hr' : (100:ℝ) ≤ r := by linarith
  have hn : (0:ℝ) < r := by linarith
  let : NeZero r := ⟨(Nat.cast_pos.mp hn).ne'⟩
  let : Nonempty (↑(unitSquare (freezeStep Y) (scaleT t))) := unit_nonempty _ _
  obtain ⟨hs,hg'⟩ := hrad hr' hrt
  refine screen_ready q (label (freezeStep Y) (scaleT t) z) f A hr hc direction_card hθ
    hθ' ?_ ?_ ?_ ?_ (exp_pos _).le hlabel hs hp j
  · intro χ hχ
    obtain ⟨i,j,hij,hij'⟩ := hf χ hχ
    refine ⟨⟨(i,j),hij⟩,?_⟩
    rw [edge_eq (gridMap n) hm]
    exact hij'
  · exact (mul_le_mul_of_nonneg_left direction_card (by positivity)).trans hA
  · intro P hP e b
    obtain ⟨h₁,_,_,h₂,h₃⟩ := q.selGood_properties (ha hP)
    refine (label_prob hz hY h₁ h₂ h₃.2 e b).trans ((add_le_add (hg P hP) hg').trans_eq ?_)
    field_simp
    ring
  · intro e i
    exact unitPool_lattice (splitTuple q.φ) (freezeStep Y) (scaleT t) z _ starO_position
      _ _ _ (mem_image.mpr ⟨i.val,i.property,rfl⟩)

theorem sample_card :
    ∀ᶠ r : ℝ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P ∧ log (Ideal.absNorm P) ≤ r/2) → (A.card:ℝ)*36 ≤ exp r := by
  let : IsPrincipalIdealRing O := seven_pid
  obtain ⟨c,hc⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  filter_upwards [eventually_ge_atTop (72*c),eventually_ge_atTop (0:ℝ)] with r hr hr₀ A ha
  have hn : 0 < (⌊exp (r/2)⌋₊:ℝ) :=
    Nat.cast_pos.mpr (Nat.floor_pos.mpr (one_le_exp (by linarith)))
  have hu : ((idealBall K ⌊exp (r/2)⌋₊).card:ℝ) / (⌊exp (r/2)⌋₊:ℝ) ≤ c :=
    hc (Set.mem_range_self _)
  have h := (div_le_iff₀ hn).mp hu
  have hc' : 0 ≤ c := (by positivity : 0 ≤
    ((idealBall K ⌊exp (r/2)⌋₊).card:ℝ) / (⌊exp (r/2)⌋₊:ℝ)).trans hu
  have hh : A ⊆ idealBall K ⌊exp (r/2)⌋₊ := by
    intro P hP
    obtain ⟨hp,he⟩ := ha P hP
    have hp' : 0 < (Ideal.absNorm P:ℝ) := Nat.cast_pos.mpr (absNorm_pos hp.ne_zero)
    exact mem_idealBall.mpr ⟨hp.ne_zero,Nat.le_floor ((log_le_iff_le_exp hp').mp he)⟩
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hh)
  have h₂ : c*36 ≤ exp (r/2) := by linarith [add_one_le_exp (r/2)]
  refine (mul_le_mul_of_nonneg_right (h₁.trans h) (by norm_num : (0:ℝ) ≤ 36)).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul h₂ (Nat.floor_le (exp_pos (r/2)).le)
    (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,add_halves]

end Window
end
end Seven
end

-- Band
section
open scoped Classical BigOperators
open Finset Filter
namespace Seven
noncomputable section
namespace Aux

open CMGold
open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] {π : O →+ G} {Δ : AddSubgroup O}
  {B C L M : ℝ} {φ ψ : AddChar G ℂ → ℂ}

def Band (π : O →+ G) (Δ : AddSubgroup O) (B L : ℝ) (φ : AddChar G ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → O),
    (∑ i ∈ s, ‖c i‖) ≤ L ∧ (∀ i ∈ s, y i ∈ Δ ∧ ht (y i) ≤ B) ∧
    ∀ χ, φ χ = ∑ i ∈ s, c i * χ (π (y i))

namespace Band

lemma mono (h : Band π Δ B L φ) (hb : B ≤ C) (hl : L ≤ M) : Band π Δ C M φ := by
  obtain ⟨ι,s,c,y,hc,hy,he⟩ := h
  exact ⟨ι,s,c,y,hc.trans hl,fun i hi => ⟨(hy i hi).1,(hy i hi).2.trans hb⟩,he⟩

lemma char (π : O →+ G) (Δ : AddSubgroup O) (y : O) (hy : y ∈ Δ) (hb : ht y ≤ B) :
    Band π Δ B 1 (fun χ => χ (π y)) :=
  ⟨Unit,{()},fun _ => 1,fun _ => y,by simp,fun _ _ => ⟨hy,hb⟩,by simp⟩

lemma const (π : O →+ G) (Δ : AddSubgroup O) (a : ℂ) :
    Band π Δ 0 ‖a‖ (fun _ => a) :=
  ⟨Unit,{()},fun _ => a,fun _ => 0,by simp,fun _ _ => ⟨Δ.zero_mem,by rw [ht_zero]⟩,
    by simp⟩

lemma smul (h : Band π Δ B L φ) (a : ℂ) :
    Band π Δ B (‖a‖*L) (fun χ => a * φ χ) := by
  obtain ⟨ι,s,c,y,hc,hy,he⟩ := h
  refine ⟨ι,s,fun i => a*c i,y,?_,hy,?_⟩
  · simpa only [norm_mul,mul_sum] using mul_le_mul_of_nonneg_left hc (norm_nonneg a)
  · simp only [he,mul_sum,mul_assoc,implies_true]

lemma add (h : Band π Δ B L φ) (k : Band π Δ C M ψ) :
    Band π Δ (max B C) (L+M) (fun χ => φ χ + ψ χ) := by
  obtain ⟨ι,s,c,y,hc,hy,he⟩ := h
  obtain ⟨κ,t,d,z,hd,hz,hf⟩ := k
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim c d,Sum.elim y z,?_,?_,?_⟩
  · simpa [sum_disjSum] using add_le_add hc hd
  · rintro (i|i) hi
    · have hh := hy i (by simpa using hi)
      exact ⟨hh.1,hh.2.trans (le_max_left _ _)⟩
    · have hh := hz i (by simpa using hi)
      exact ⟨hh.1,hh.2.trans (le_max_right _ _)⟩
  · simp [he,hf,sum_disjSum]

lemma mul (h : Band π Δ B L φ) (k : Band π Δ C M ψ) :
    Band π Δ (B+C) (L*M) (fun χ => φ χ * ψ χ) := by
  obtain ⟨ι,s,c,y,hc,hy,he⟩ := h
  obtain ⟨κ,t,d,z,hd,hz,hf⟩ := k
  refine ⟨ι × κ,s ×ˢ t,fun i => c i.1*d i.2,fun i => y i.1+z i.2,?_,?_,?_⟩
  · simp only [norm_mul,sum_product,← mul_sum,← sum_mul]
    exact mul_le_mul hc hd (by positivity) ((by positivity : 0 ≤ ∑ i ∈ s, ‖c i‖).trans hc)
  · intro i hi
    obtain ⟨hs,ht⟩ := mem_product.mp hi
    exact ⟨Δ.add_mem (hy _ hs).1 (hz _ ht).1,
      (ht_add_le _ _).trans (add_le_add (hy _ hs).2 (hz _ ht).2)⟩
  · intro χ
    dsimp only
    rw [he,hf,sum_product,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_add,AddChar.map_add_eq_mul]
    ring

lemma conjBand [Fintype G] (h : Band π Δ B L φ) :
    Band π Δ B L (fun χ => conj (φ χ)) := by
  obtain ⟨ι,s,c,y,hc,hy,he⟩ := h
  refine ⟨ι,s,fun i => conj (c i),fun i => -y i,by simpa using hc,?_,?_⟩
  · exact fun i hi => ⟨Δ.neg_mem (hy i hi).1,by rw [ht_neg]; exact (hy i hi).2⟩
  · simp [he,map_sum,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

lemma pow (h : Band π Δ B L φ) (n : ℕ) :
    Band π Δ (n*B) (L^n) (fun χ => φ χ^n) := by
  induction n with
  | zero => simpa using const π Δ 1
  | succ n ih => simpa [add_mul,pow_succ] using ih.mul h

lemma sum {ι : Type*} (s : Finset ι) {l : ι → ℝ} {u : ι → AddChar G ℂ → ℂ}
    (hb : 0 ≤ B) (h : ∀ i ∈ s, Band π Δ B (l i) (u i)) :
    Band π Δ B (∑ i ∈ s, l i) (fun χ => ∑ i ∈ s, u i χ) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const π Δ 0).mono hb le_rfl
  | insert a s ha ih =>
    simpa [ha] using (h a (mem_insert_self _ _)).add
      (ih fun i hi => h i (mem_insert_of_mem hi))

lemma prod {ι : Type*} (s : Finset ι) {b l : ι → ℝ} {u : ι → AddChar G ℂ → ℂ}
    (h : ∀ i ∈ s, Band π Δ (b i) (l i) (u i)) :
    Band π Δ (∑ i ∈ s, b i) (∏ i ∈ s, l i) (fun χ => ∏ i ∈ s, u i χ) := by
  induction s using Finset.induction_on with
  | empty => simpa using const π Δ 1
  | insert a s ha ih =>
    simpa [ha] using (h a (mem_insert_self _ _)).mul
      (ih fun i hi => h i (mem_insert_of_mem hi))


lemma avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {u : ι → AddChar G ℂ → ℂ} (hb : 0 ≤ B) (h : ∀ i ∈ s, Band π Δ B L (u i)) :
    Band π Δ B L (fun χ => 𝔼 i ∈ s, u i χ) := by
  have hc : (s.card:ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have he := (sum s (l:=fun _ => L) hb h).smul (s.card:ℂ)⁻¹
  simpa [expect_eq_sum_div_card,div_eq_mul_inv,mul_comm _ (s.card:ℂ)⁻¹,
    mul_assoc,← mul_assoc _ _ L,hc] using he


end Band

namespace Band

variable {ι : Type*} {s : Finset ι} {c : ι → ℂ}

lemma weighted (s : Finset ι) (c : ι → ℂ) (f : ι → ℝ) :
    (∑ i ∈ s, ‖c i‖ * f i)^2 ≤ (∑ i ∈ s, ‖c i‖) * ∑ i ∈ s, ‖c i‖ * f i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt ‖c i‖)
    (fun i => Real.sqrt ‖c i‖ * f i)
  simpa only [← mul_assoc,← sq,Real.sq_sqrt (norm_nonneg _),mul_pow] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
lemma fourth_sum (s : Finset ι) (c f : ι → ℂ) :
    ‖∑ i ∈ s, c i * f i‖^4 ≤ (∑ i ∈ s, ‖c i‖)^3 * ∑ i ∈ s, ‖c i‖ * ‖f i‖^4 := by
  have h := norm_sum_le s (fun i => c i * f i)
  simp only [norm_mul] at h
  have k := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (weighted s c fun i => ‖f i‖)
  have he := pow_le_pow_left₀ (sq_nonneg _) k 2
  rw [← pow_mul,show 2*2=4 by decide,mul_pow] at he
  apply he.trans
  rw [show 3 = 2+1 by decide,pow_succ _ 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs := weighted s c (fun i => ‖f i‖^2)
  simp only [show ∀ x : ℝ, (x^2)^2 = x^4 by intro x; ring] at hs
  exact hs

variable [Fintype G]

lemma shift (y : ι → O)
    (he : ∀ χ, φ χ = ∑ i ∈ s, c i * χ (π (y i))) (f : G → ℂ) (x : G) :
    wedgeInv (fun χ => φ χ * fiberFourier f χ) x =
      ∑ i ∈ s, c i * f (x-π (y i)) := by
  simp only [wedgeInv,he,sum_mul]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← wedge_inv_fourier f (x-π (y i)),wedgeInv,mul_expect]
  apply expect_congr rfl
  intro χ _
  rw [neg_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

lemma vanish (h : Band π Δ B L φ) (f : G → ℂ) (x : G)
    (hz : ∀ y ∈ Δ, ht y ≤ B → f (x-π y) = 0) :
    wedgeInv (fun χ => φ χ * fiberFourier f χ) x = 0 := by
  obtain ⟨ι,s,c,y,_,hy,he⟩ := h
  rw [shift y he]
  exact sum_eq_zero fun i hi => by rw [hz _ (hy i hi).1 (hy i hi).2,mul_zero]

lemma fourth (h : Band π Δ B L φ) (f : G → ℂ) :
    (∑ x, ‖wedgeInv (fun χ => φ χ * fiberFourier f χ) x‖^4) ≤
      L^4 * ∑ x, ‖f x‖^4 := by
  obtain ⟨ι,s,c,y,hc,_,he⟩ := h
  simp_rw [shift y he]
  refine (sum_le_sum fun x _ => fourth_sum s c (fun i => f (x-π (y i)))).trans ?_
  rw [← mul_sum,sum_comm]
  have hh (i : ι) : (∑ x, ‖f (x-π (y i))‖^4) = ∑ x, ‖f x‖^4 :=
    Equiv.sum_comp (Equiv.subRight (π (y i))) (fun x => ‖f x‖^4)
  simp_rw [← mul_sum,hh]
  rw [← sum_mul,← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 4) (by positivity)

end Band

end Aux
end
end Seven
end

-- WindowPoly
section
open Finset
open scoped Classical BigOperators ComplexConjugate unitInterval
namespace Seven
noncomputable section
namespace Window
open Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def polyWeight (x : ι → I) (u : ι → Fin (n+1)) := ∏ i, bernstein n (u i) (x i)

def polyNode (u : ι → Fin (n+1)) : ι → I := fun i => bernstein.z (u i)

lemma poly_sum (n : ℕ) (x : ι → I) :
    ∑ u : ι → Fin (n+1), polyWeight x u = 1 := by
  unfold polyWeight
  rw [← Fintype.prod_sum (fun i (j:Fin (n+1)) => bernstein n j (x i))]
  simp

omit [DecidableEq ι] in
lemma poly_nonneg (x : ι → I) (u : ι → Fin (n+1)) : 0 ≤ polyWeight x u :=
  prod_nonneg fun _ _ => bernstein_nonneg

lemma poly_second (hn : n ≠ 0) (x : ι → I) (i : ι) :
    (∑ u : ι → Fin (n+1), ((x i:ℝ) - polyNode u i)^2 * polyWeight x u) ≤ 1/(n:ℝ) := by
  let a (j : ι) (k : Fin (n+1)) :=
    (if i = j then ((x j:ℝ)-bernstein.z k)^2 else 1) * bernstein n k (x j)
  have h (u : ι → Fin (n+1)) : ((x i:ℝ)-polyNode u i)^2 * polyWeight x u =
      ∏ j, a j (u j) := by
    simp only [a,prod_mul_distrib,polyNode,polyWeight,prod_ite_eq,mem_univ,ite_true]
  have h' (j : ι) : ∑ k, a j k = if i = j then (x i:ℝ)*(1-x i)/n else 1 := by
    by_cases he : i = j
    · subst j
      simpa [a] using bernstein.variance hn (x i)
    simp [a,he]
  simp_rw [h]
  rw [← Fintype.prod_sum a]
  simp only [h',prod_ite_eq,mem_univ,ite_true]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((x i:ℝ)-1/2)])
    (Nat.cast_nonneg _)

def interpolate (n : ℕ) (F : (ι → I) → ℝ) (x : ι → I) :=
  ∑ u : ι → Fin (n+1), F (polyNode u) * polyWeight x u

lemma poly_error (hn : n ≠ 0) {F : (ι → I) → ℝ} {L : ℝ}
    (h : ∀ (x y : ι → I) (d : ℝ), 0 ≤ d → (∀ i, |(x i:ℝ)-y i| ≤ d) →
      |F x-F y| ≤ L*d) (x : ι → I) :
    (F x - interpolate n F x)^2 ≤ L^2*(Fintype.card ι:ℝ)/n := by
  let D (u : ι → Fin (n+1)) := ∑ i, ((x i:ℝ)-polyNode u i)^2
  have hd (u) : 0 ≤ D u := sum_nonneg fun _ _ => sq_nonneg _
  have hu (u : ι → Fin (n+1)) :
      (F x - F (polyNode u))^2 ≤ L^2 * D u := by
    have hc (i : ι) : |(x i:ℝ)-polyNode u i| ≤ Real.sqrt (D u) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg ((x j:ℝ)-polyNode u j)) (mem_univ i))
    have hp := pow_le_pow_left₀ (abs_nonneg _) (h x (polyNode u) _ (Real.sqrt_nonneg _) hc) 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt (hd _)] at hp
  have hv : ∑ u : ι → Fin (n+1), D u * polyWeight x u ≤ (Fintype.card ι:ℝ)/n := by
    simp only [D,sum_mul]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => poly_second hn x i).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_univ,mul_one_div]
  have he : F x - interpolate n F x =
      ∑ u : ι → Fin (n+1), (F x - F (polyNode u))*polyWeight x u := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,poly_sum,mul_one,interpolate]
  rw [he]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun u => polyWeight x u)
    (g := fun u => L^2*(D u * polyWeight x u))
    (fun u _ => poly_nonneg _ _) (fun u _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hd u) (poly_nonneg _ _))) ?_).trans ?_
  · intro u _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (hu u) (sq_nonneg _)).trans_eq (by ring)
  rw [poly_sum,one_mul,← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

variable {G : Type} [AddCommGroup G] {φ : O →+ G} {Δ : AddSubgroup O} {B : ℝ}

def polyFee (n : ℕ) (i : Fin (n+1)) :=
  (1:ℝ)^i.val * 2^(n-i.val) * (n.choose i.val:ℝ)

lemma polyFee_sum (n : ℕ) : ∑ i, polyFee n i = 3^n := by
  rw [show (3:ℝ) = 1+2 by norm_num,add_pow,Finset.sum_range]
  rfl

lemma poly_band (hB : 0 ≤ B) (x : AddChar G ℂ → I)
    (hx : Band φ Δ B 1 (fun χ => ((x χ:ℝ):ℂ))) (i : Fin (n+1)) :
    Band φ Δ (n*B) (polyFee n i) (fun χ => (bernstein n i (x χ):ℂ)) := by
  have hy : Band φ Δ B 2 (fun χ => ((1-(x χ:ℝ):ℝ):ℂ)) := by
    have he := (Band.const φ Δ 1).add (hx.smul (-1))
    simpa [max_eq_right hB,sub_eq_add_neg,one_add_one_eq_two] using he
  have he := ((hx.pow i.val).mul (hy.pow (n-i.val))).smul (n.choose i.val:ℂ)
  have hb : ((i.val:ℝ)*B + ((n-i.val:ℕ):ℝ)*B) = n*B := by
    rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le i.is_le]
  have ht := he.mono hb.le (M:=polyFee n i) (by simp [polyFee,mul_comm])
  simpa only [bernstein_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_one,mul_assoc] using ht

theorem interpolation_band (hB : 0 ≤ B) (x : AddChar G ℂ → ι → I)
    (hx : ∀ i, Band φ Δ B 1 (fun χ => ((x χ i:ℝ):ℂ)))
    {F : (ι → I) → ℝ} {C : ℝ} (hF : ∀ y, |F y| ≤ C) (n : ℕ) :
    Band φ Δ (Fintype.card ι*(n*B)) (C * (3^n)^Fintype.card ι)
      (fun χ => (interpolate n F (x χ):ℂ)) := by
  have hm : (3^n:ℝ)^Fintype.card ι =
      ∑ u : ι → Fin (n+1), ∏ i, polyFee n (u i) := by
    rw [← Fintype.prod_sum (fun (_ : ι) => polyFee n)]
    simp [polyFee_sum]
  rw [hm,mul_sum]
  simp only [interpolate,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Band.sum _ (by positivity)
  intro u _
  have hp := Band.prod univ (fun i _ => poly_band hB (fun χ => x χ i) (hx i) (u i))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hp
  have hh := hp.smul (F (polyNode u):ℂ)
  unfold polyWeight
  simp only [Complex.ofReal_prod]
  exact hh.mono le_rfl (mul_le_mul_of_nonneg_right (by simpa using hF (polyNode u))
    (prod_nonneg fun i _ => by unfold polyFee; positivity))

def axisValue (z : ℂ) (b : Bool) := if b then z.re else z.im

def encode (z : ℂ) (h : ‖z‖ ≤ 1) (b : Bool) : I :=
  ⟨(axisValue z b+1)/2,by
    have ha : |axisValue z b| ≤ 1 := by
      unfold axisValue
      split
      · exact (Complex.abs_re_le_norm _).trans h
      exact (Complex.abs_im_le_norm _).trans h
    exact ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩⟩

lemma band_axis [Fintype G] {u : AddChar G ℂ → ℂ} (hu : Band φ Δ B 1 u) (b : Bool) :
    Band φ Δ B 1 (fun χ => (axisValue (u χ) b:ℂ)) := by
  have hr : Band φ Δ B 1 (fun χ => ((u χ).re:ℂ)) := by
    have hh := (hu.add hu.conjBand).smul (1/2)
    simp only [norm_div,norm_one,Complex.norm_ofNat,max_self] at hh
    convert hh using 1
    · norm_num
    funext χ
    rw [Complex.re_eq_add_conj]
    ring
  cases b
  · have hv : Band φ Δ B 1 (fun χ => -Complex.I * u χ) := by
      simpa using hu.smul (-Complex.I)
    have hh := (hv.add hv.conjBand).smul (1/2)
    simp only [norm_div,norm_one,Complex.norm_ofNat,max_self] at hh
    convert hh using 1
    · norm_num
    funext χ
    change ((u χ).im:ℂ) = _
    rw [show (u χ).im = (-Complex.I*u χ).re by simp [Complex.mul_re],Complex.re_eq_add_conj]
    ring
  exact hr

lemma band_encode [Fintype G] (hB : 0 ≤ B) {u : AddChar G ℂ → ℂ}
    (h : ∀ χ, ‖u χ‖ ≤ 1) (hu : Band φ Δ B 1 u) (b : Bool) :
    Band φ Δ B 1 (fun χ => ((encode (u χ) (h χ) b:ℝ):ℂ)) := by
  have hh := ((band_axis hu b).add (Band.const φ Δ 1)).smul (1/2)
  simp only [norm_div,norm_one,Complex.norm_ofNat,max_eq_left hB] at hh
  convert hh using 1
  · norm_num
  funext χ
  simp only [encode,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add,
    Complex.ofReal_one]
  ring

def decode (x : Bool → I) : ℂ :=
  (2*(x true:ℝ)-1:ℝ) + (2*(x false:ℝ)-1:ℝ)*Complex.I

lemma decode_encode (z : ℂ) (h : ‖z‖ ≤ 1) : decode (encode z h) = z := by
  apply Complex.ext <;> simp [encode,decode,axisValue,Complex.mul_im,Complex.mul_re] <;> ring

lemma decode_lip (x y : Bool → I) {d : ℝ} (h : ∀ b, |(x b:ℝ)-y b| ≤ d) :
    ‖decode x - decode y‖ ≤ 4*d := by
  have hr : |(decode x-decode y).re| ≤ 2*d := by
    rw [show (decode x-decode y).re = 2*((x true:ℝ)-y true) by
      simp [decode,Complex.mul_re]; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  have hi : |(decode x-decode y).im| ≤ 2*d := by
    rw [show (decode x-decode y).im = 2*((x false:ℝ)-y false) by
      simp [decode,Complex.mul_im]; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hr,hi])

def edgeClip (x : ℝ) := min 1 (max 0 x)
def rise (t w x : ℝ) := edgeClip ((x-t)/w)

lemma clip_bounds (x) : 0 ≤ edgeClip x ∧ edgeClip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

lemma clip_lip (x y : ℝ) : |edgeClip x - edgeClip y| ≤ |x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  have h₃ := abs_nonneg (x-y)
  rw [abs_le]
  unfold edgeClip
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

lemma rise_lip (t : ℝ) {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |rise t w x - rise t w y| ≤ |x-y|/w := by
  refine (clip_lip _ _).trans_eq ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hw]

def ratio (b x : ℝ) := rise b b x / max b x

lemma ratio_range {b : ℝ} (hb : 0 < b) (x : ℝ) : |ratio b x| ≤ 1/b := by
  have hh : 0 < max b x := hb.trans_le (le_max_left ..)
  have hs := clip_bounds ((x-b)/b)
  unfold ratio rise
  rw [abs_div,abs_of_pos hh,abs_of_nonneg hs.1]
  exact div_le_div₀ zero_le_one hs.2 hb (le_max_left ..)

lemma ratio_lip {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |ratio b x - ratio b y| ≤ (2/b^2) * |x-y| := by
  let X := max b x
  let Y := max b y
  have hx : b ≤ X := le_max_left ..
  have hy : b ≤ Y := le_max_left ..
  have hxy : |X-Y| ≤ |x-y| := by
    have h₁ := le_abs_self (x-y)
    have h₂ := neg_le_abs (x-y)
    have h₃ := abs_nonneg (x-y)
    rw [abs_le]
    unfold X Y
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  have hp : 0 < X := hb.trans_le hx
  have hq : 0 < Y := hb.trans_le hy
  have hm : |rise b b y| ≤ 1 := by
    have hh := clip_bounds ((y-b)/b)
    rw [rise,abs_of_nonneg hh.1]
    exact hh.2
  rw [show ratio b x - ratio b y =
    (rise b b x-rise b b y)/X + rise b b y * ((Y-X)/(X*Y)) by
      change rise b b x/X - rise b b y/Y = _
      field_simp
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hp,abs_mul,abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm Y X]
  refine (add_le_add (div_le_div₀ (by positivity) (rise_lip b hb x y) hb hx)
    (mul_le_mul hm (div_le_div₀ (by positivity) hxy (mul_pos hb hb)
      (mul_le_mul hx hy hb.le hp.le)) (by positivity) zero_le_one)).trans_eq ?_
  ring

lemma ratio_identity {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ratio b x * x = rise b b x := by
  rcases le_total b x with h|h
  · rw [ratio,max_eq_right h,div_mul_cancel₀ _ (hb.trans_le h).ne']
  have h₀ : rise b b x = 0 := by
    rw [rise,edgeClip,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le),
      min_eq_right zero_le_one]
  rw [ratio,h₀,zero_div,zero_mul]

lemma lip_product {a b x y A B u v : ℝ}
    (ha : |a| ≤ A) (hb : |y| ≤ B) (hu : |x-y| ≤ u) (hv : |a-b| ≤ v) :
    |a*x - b*y| ≤ A*u + v*B := by
  rw [show a*x-b*y = a*(x-y)+(a-b)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hv hb (abs_nonneg _) ((abs_nonneg _).trans hv))

end Window
end
end Seven
end

-- SelbergFourth
section
/-!
# Uniform upper sieve and fourth moments of the actual unit averages

On a logarithmic half-band the forbidden mass is bounded, independently
of the frozen level. Spend one more multiple of the truncation depth on
each successive lower band. This keeps the total log modulus bounded by
a fixed multiple of the largest log norm.
-/

open Finset NumberField CMGold Filter
open scoped Classical BigOperators
namespace Seven
noncomputable section

namespace Fourth

structure Budget (a : ℕ) (R₀ : ℝ) : Prop where
  pos : 0 < a
  large : 2 ≤ R₀
  band : ∀ R : ℝ, R₀ < R → ∀ s ⊆ oneDegreeBand K (R/2) R,
    2 * Real.exp (24 * ∑ P ∈ s,1/(Ideal.absNorm P:ℝ)) ≤ (2:ℝ)^a

theorem exists_budget : ∃ a R₀, Budget a R₀ := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (2 * Real.exp (24*(Real.log 2 + C)))))).exists
  refine ⟨a,max 2 (2*r),ha,le_max_left _ _,?_⟩
  intro R hR s hs
  have h₁ : 0 < R := lt_trans zero_lt_two ((le_max_left _ _).trans_lt hR)
  have h₂ : r ≤ R/2 := by linarith [(le_max_right _ _).trans_lt hR]
  have hh := (abs_le.mp (hr (R/2) h₂ R (by linarith))).2
  rw [show R/(R/2)=2 by field_simp] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
      (fun P _ _ => by positivity)).trans (by linarith :
      (∑ P ∈ oneDegreeBand K (R/2) R,1/(Ideal.absNorm P:ℝ)) ≤ Real.log 2 + C)) (by norm_num)))
      (by norm_num : (0:ℝ)≤2)) ha'

def logCost (s : Finset (Ideal O)) := ∑ P ∈ s,Real.log (Ideal.absNorm P)
def logCap (a i : ℕ) (R : ℝ) := 2 * a * ((i:ℝ)+2) * R

variable {a i : ℕ} {R R₀ : ℝ} {A : Finset (Ideal O)} {p : Ideal O → ℝ}

private lemma band_product (hb : Budget a R₀) (hR : R₀ < R)
    (hA : A ⊆ oneDegreeBand K (R/2) R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ)) :
    2 * (∏ P ∈ A, (1 + 2*p P)) ≤ (2:ℝ)^a * ∏ P ∈ A,(1-p P) := by
  have h₁ (P) (h : P ∈ A) := (hp P h).1.1
  have h₂ (P) (h : P ∈ A) : 0 ≤ 1-p P := by linarith [(hp P h).1.2]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb.band R hR A hA)
    (prod_nonneg h₂))
  rw [mul_assoc,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod₀ (fun P h => by have := h₁ P h; positivity)
  intro P h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (h₂ P h))
  have hh : 6*p P ≤ 24*(1/(Ideal.absNorm P:ℝ)) := by
    rw [mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hp P h).2 (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_left hh 1) (h₂ P h))
  nlinarith [mul_le_mul_of_nonneg_left (hp P h).1.2 (h₁ P h),h₁ P h]

private lemma spend_bound {d e : Finset (Ideal O)} (hR : 0 < R)
    (hd : d.card ≤ a*(i+1)) (hd' : ∀ P ∈ d, Real.log (Ideal.absNorm P) ≤ R)
    (hde : Disjoint d e) (he : logCost e ≤ logCap a (i+1) (R/2)) :
    logCost (d ∪ e) ≤ logCap a i R := by
  have h₁ := sum_le_sum hd'
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (d.card:ℝ) ≤ _) hR.le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₂
  rw [logCost,sum_union hde,logCap]
  rw [logCost,logCap,Nat.cast_add,Nat.cast_one] at he
  linarith

variable {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {M ε : ℝ}

private lemma sieve_step (hb : Budget a R₀) (hR : R₀ < R)
    (hA : A ⊆ oneDegreeBand K (R/2) R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hM : 0 ≤ M)
    (h : ∀ d ⊆ A,d.card ≤ a*(i+1) →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - M * ∏ P ∈ d,p P| ≤
        1/(2:ℝ)^(a*(i+1)) * (M * ∏ P ∈ d,p P)) :
    |(∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) - M * ∏ P ∈ A,(1-p P)| ≤
      1/(2:ℝ)^(a*i) * (M * ∏ P ∈ A,(1-p P)) := by
  have hu (P) (h : P ∈ A) : p P ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hp P h).1.1,by linarith [(hp P h).1.2]⟩
  apply (weighted_nohit A g p hg hu (by positivity) hM hw h).trans
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  have h₁ := mul_le_mul_of_nonneg_left (band_product hb hR hA hp) hM
  field_simp
  linarith

private lemma sieve_aux (hb : Budget a R₀) (hR : 1 ≤ R)
    (hA : A ⊆ oneDegreeBand K R₀ R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hM : 0 ≤ M)
    (hε : ε ≤ 1 / ((2:ℝ)^i*R)^a) {j : ℕ} (hj : R ≤ (2:ℝ)^j * R₀)
    (h : ∀ d ⊆ A,logCost d ≤ logCap a i R →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - M * ∏ P ∈ d,p P| ≤
        ε * (M * ∏ P ∈ d,p P)) :
    |(∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) - M * ∏ P ∈ A,(1-p P)| ≤
      1/(2:ℝ)^(a*i) * (M * ∏ P ∈ A,(1-p P)) := by
  induction j generalizing i R A w M
  all_goals
    by_cases hR' : R₀ < R
    case neg =>
      have ha : A = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP => by
        obtain ⟨_,h₁,h₂⟩ := (mem_oneDegreeBand K).mp (hA hP)
        exact hR' (Real.exp_lt_exp.mp (h₁.trans_le h₂))
      subst A
      have hh := h ∅ (by simp) (by simp [logCost,logCap]; positivity)
      simp only [prod_empty,mul_one] at hh ⊢
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ hM
      apply hε.trans
      rw [Nat.mul_comm a i,pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) hR) _)
  · exact (not_le_of_gt hR' (by simpa using hj)).elim
  · rename_i j ih
    let b (P : Ideal O) := Real.exp (R/2) < (Ideal.absNorm P:ℝ)
    let U := A.filter b
    let L := A.filter (fun P => ¬ b P)
    have hU : U ⊆ oneDegreeBand K (R/2) R := by
      intro P hP
      obtain ⟨hP,hP'⟩ := mem_filter.mp hP
      obtain ⟨hp,_,hu⟩ := (mem_oneDegreeBand K).mp (hA hP)
      exact (mem_oneDegreeBand K).mpr ⟨hp,hP',hu⟩
    have hL : L ⊆ oneDegreeBand K R₀ (R/2) := by
      intro P hP
      obtain ⟨hP,hP'⟩ := mem_filter.mp hP
      obtain ⟨hp,hl,_⟩ := (mem_oneDegreeBand K).mp (hA hP)
      exact (mem_oneDegreeBand K).mpr ⟨hp,hl,not_lt.mp hP'⟩
    have hd : Disjoint U L := disjoint_filter_filter_not _ _ _
    have hu : U ∪ L = A := filter_union_filter_not_eq _ _
    have h₁ (x) (hx : x ∈ S) : 0 ≤ w x * ∏ P ∈ L,(1-g P x) :=
      mul_nonneg (hw x hx) (prod_nonneg fun P hP =>
        sub_nonneg.mpr (hg P (mem_filter.mp hP).1 x hx).2)
    have h₂ : 0 ≤ M * ∏ P ∈ L,(1-p P) :=
      mul_nonneg hM (prod_nonneg fun P hP =>
        sub_nonneg.mpr ((hp P (mem_filter.mp hP).1).1.2.trans (by norm_num)))
    have hrec : ∀ d ⊆ U,d.card ≤ a*(i+1) →
        |(∑ x ∈ S,(w x * ∏ P ∈ L,(1-g P x)) * ∏ P ∈ d,g P x) -
          (M * ∏ P ∈ L,(1-p P)) * ∏ P ∈ d,p P| ≤
        1/(2:ℝ)^(a*(i+1)) * ((M * ∏ P ∈ L,(1-p P)) * ∏ P ∈ d,p P) := by
      intro d hd' hcard
      have hdA : d ⊆ A := hd'.trans (filter_subset _ _)
      have h₃ (x) (hx : x ∈ S) : 0 ≤ w x * ∏ P ∈ d,g P x :=
        mul_nonneg (hw x hx) (prod_nonneg fun P hP => (hg P (hdA hP) x hx).1)
      have h₄ : 0 ≤ M * ∏ P ∈ d,p P :=
        mul_nonneg hM (prod_nonneg fun P hP => (hp P (hdA hP)).1.1)
      have h₅ (P) (hP : P ∈ d) : Real.log (Ideal.absNorm P) ≤ R := by
        obtain ⟨hh,_,hu⟩ := (mem_oneDegreeBand K).mp (hA (hdA hP))
        exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hh.pos)).mpr hu
      have h₆ : ε ≤ 1 / ((2:ℝ)^(i+1)*(R/2))^a := by
        rw [pow_succ,show (2:ℝ)^i * 2 * (R/2) = 2^i * R by ring]
        exact hε
      have h₇ : R/2 ≤ (2:ℝ)^j * R₀ := by rw [pow_succ] at hj; linarith
      have h₈ := ih (by linarith [hb.large] : 1 ≤ R/2) hL
        (fun P hP => hp P (mem_filter.mp hP).1) (fun P hP => hg P (mem_filter.mp hP).1)
        h₃ h₄ h₆ h₇ (by
          intro e he hc
          have hde := Disjoint.mono hd' he hd
          have h' := h (d ∪ e) (union_subset hdA (he.trans (filter_subset _ _)))
            (spend_bound (by linarith : 0 < R) hcard h₅ hde hc)
          simpa only [prod_union hde,mul_assoc] using h')
      simpa only [mul_right_comm (w _),mul_right_comm M] using h₈
    have hh := sieve_step hb hR' hU (fun P hP => hp P (mem_filter.mp hP).1) g
      (fun P hP => hg P (mem_filter.mp hP).1) h₁ h₂ hrec
    have h' : L ∪ U = A := (union_comm _ _).trans hu
    rw [← h']
    simpa only [prod_union hd.symm,mul_assoc] using hh

theorem sieve (hb : Budget a R₀) (hR : 1 ≤ R) (hA : A ⊆ oneDegreeBand K R₀ R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hε : ε ≤ 1/R^a)
    (h : ∀ d ⊆ A,logCost d ≤ 4*a*R →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - ∏ P ∈ d,p P| ≤ ε * ∏ P ∈ d,p P) :
    (∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) ≤ 2 * ∏ P ∈ A,(1-p P) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
    (show 0 < R₀ by linarith [hb.large]) |>.eventually (eventually_ge_atTop R)).exists
  have ht := sieve_aux (i := 0) hb hR hA hp g hg hw zero_le_one (by simpa using hε)
    (j := j) hj (fun d hd hcost => by
      have hc : logCost d ≤ 4*a*R := by
        rw [logCap,Nat.cast_zero] at hcost
        linarith
      simpa using h d hd hc)
  simp only [one_mul,mul_zero,pow_zero,div_one] at ht
  linarith [(abs_le.mp ht).2]

section Residues

variable {F : Ideal O → Type*} [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)]
  {I : Type*} {t : Finset I} {x : Ω → ∀ P,F P} {y : I → ∀ P,F P}

def noMass (A : Finset (Ideal O)) (y : I → ∀ P,F P) (t : Finset I) : ℝ :=
  noHitMass F (unitTargets t y) A

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
lemma all_avoids (A : Finset (Ideal O)) (y : I → ∀ P,F P) (t : Finset I)
    (x : Ω → ∀ P,F P) (u : Ω) :
    (∏ v ∈ t,unitAvoids A x y u v) = avoids A (unitTargets t y) x u := by
  unfold unitAvoids avoids
  rw [Finset.prod_comm]
  refine prod_congr rfl fun P _ => ?_
  by_cases h : x u P ∈ unitTargets t y P
  · rw [ite_eq_left h,sub_self]
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    exact prod_eq_zero hv (by simp [he])
  · rw [ite_eq_right h,sub_zero]
    refine prod_eq_one fun v hv => ?_
    have hne : x u P ≠ y v P := fun he => h (mem_image.mpr ⟨v,hv,he.symm⟩)
    simp [hne]

theorem sieve_targets (hb : Budget a R₀) (hR : 1 ≤ R) (hA : A ⊆ oneDegreeBand K R₀ R)
    (hF : ∀ P ∈ A, Fintype.card (F P) = Ideal.absNorm P)
    (hw : ∀ u ∈ S,0 ≤ w u) (hε : ε ≤ 1/R^a)
    (h : ∀ d ⊆ A,logCost d ≤ 4*a*R → CRTApprox S w F x d ε)
    (y : I → ∀ P,F P) (ht : t.card ≤ 4) :
    (∑ u ∈ S,w u * ∏ v ∈ t,unitAvoids A x y u v) ≤ 2 * noMass A y t := by
  let g (P : Ideal O) (u : Ω) : ℝ := if x u P ∈ unitTargets t y P then 1 else 0
  let p (P : Ideal O) := ((unitTargets t y P).card:ℝ)/Fintype.card (F P)
  have hp (P) (hP : P ∈ A) : p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ) := by
    have h₁ : ((unitTargets t y P).card:ℝ) ≤ 4 := by
      exact_mod_cast (show (unitTargets t y P).card ≤ 4 from card_image_le.trans ht)
    have h₂ : (8:ℝ) ≤ Ideal.absNorm P := by
      obtain ⟨_,hL,_⟩ := (mem_oneDegreeBand K).mp (hA hP)
      have h₃ : 7 < (Ideal.absNorm P:ℝ) :=
        (by
          have h₂' : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_gt_d9,Real.exp_le_exp.mpr hb.large] : (7:ℝ) ≤ Real.exp R₀).trans_lt hL
      exact_mod_cast (show 8 ≤ Ideal.absNorm P from Nat.succ_le_iff.mpr
        (by exact_mod_cast h₃ : 7 < Ideal.absNorm P))
    unfold p
    rw [hF P hP]
    exact ⟨⟨by positivity,(div_le_iff₀ (by linarith : (0:ℝ)<Ideal.absNorm P)).mpr
      (by linarith)⟩,div_le_div_of_nonneg_right h₁ (by positivity)⟩
  simp_rw [all_avoids]
  exact sieve hb hR hA hp g (fun _ _ _ _ => by unfold g; split <;> simp) hw hε
    (fun d hd hc => (h d hd hc).subsets (unitTargets t y))

variable [DecidableEq I] {bad : I → I → Ideal O → Prop}

omit [∀ P,Nonempty (F P)] in
private lemma noMass_insert_local (y : I → ∀ P,F P) (i : I) (t : Finset I)
    (P : Ideal O) (hp : Prime P) (hF : Fintype.card (F P) = Ideal.absNorm P)
    (hc : ∀ j ∈ t,y i P = y j P → bad j i P) :
    1 - ((unitTargets (insert i t) y P).card:ℝ)/Fintype.card (F P) ≤
    (1 - ((unitTargets t y P).card:ℝ)/Fintype.card (F P)) * (1 - 1/(Ideal.absNorm P:ℝ)) *
      Real.exp (2 * ∑ j ∈ t, if bad j i P then 1/(Ideal.absNorm P:ℝ) else 0) := by
  let d := unitTargets t y P
  have hq : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime hp
  have hq' : (0:ℝ) < Ideal.absNorm P := by linarith
  have hd : (d.card:ℝ) ≤ Ideal.absNorm P := by
    rw [← hF]; exact_mod_cast card_le_univ d
  have h₁ : 0 ≤ 1-(d.card:ℝ)/Ideal.absNorm P :=
    sub_nonneg.mpr (div_le_one_of_le₀ hd hq'.le)
  have h₂ : 0 ≤ 1-1/(Ideal.absNorm P:ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hq'.le)
  have h₃ := mul_nonneg h₁ h₂
  have he : unitTargets (insert i t) y P = insert (y i P) d := image_insert _ _ _
  rw [he,hF]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h₃)
  let r (j) := if bad j i P then 1/(Ideal.absNorm P:ℝ) else 0
  have hr (j) (_ : j ∈ t) : 0 ≤ r j := by unfold r; split <;> positivity
  by_cases h : y i P ∈ d
  · rw [insert_eq_of_mem h]
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have hs := single_le_sum hr hj
    rw [show r j = 1/(Ideal.absNorm P:ℝ) from ite_eq_left (hc j hj he.symm)] at hs
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) 1) h₃)
    rw [mul_assoc]
    apply le_mul_of_one_le_right h₁
    field_simp
    nlinarith
  · rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    apply le_trans _ (le_mul_of_one_le_right h₃ (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (sum_nonneg hr))))
    field_simp
    nlinarith

omit [∀ P,Nonempty (F P)] in
private lemma noMass_insert (hp : ∀ P ∈ A,Prime P) (hF : ∀ P ∈ A,
    Fintype.card (F P) = Ideal.absNorm P) (i : I) (t : Finset I)
    (hc : ∀ P ∈ A,∀ j ∈ t,y i P = y j P → bad j i P) :
    noMass A y (insert i t) ≤ noMass A y t * primeDensity A *
      Real.exp (2 * ∑ j ∈ t,collisionMass A (bad j) i) := by
  have he : ∑ j ∈ t,collisionMass A (bad j) i =
      ∑ P ∈ A, ∑ j ∈ t, if bad j i P then 1/(Ideal.absNorm P:ℝ) else 0 := by
    simp only [collisionMass,sum_filter]
    exact sum_comm
  rw [he,mul_sum,Real.exp_sum,noMass,noHitMass,noMass,noHitMass,primeDensity,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun P _ => ?_) fun P hP =>
    noMass_insert_local y i t P (hp P hP) (hF P hP) (hc P hP)
  exact sub_nonneg.mpr (div_le_one_of_le₀
    (by exact_mod_cast card_le_univ (unitTargets (insert i t) y P)) (by positivity))

def momentCost (A : Finset (Ideal O)) (U : Finset I) (E : ℝ) :=
  4 + U.card * primeDensity A * (1 + 4 * E)

private lemma collision_exp {t : Finset I} (ht : t.card ≤ 4) (i : I) (hi : i ∉ t) :
    Real.exp (2 * ∑ j ∈ t,collisionMass A (bad j) i) ≤
    1 + ∑ j ∈ t, if i = j then 0 else Real.exp (8*collisionMass A (bad j) i) := by
  by_cases h : t.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image t (fun j => collisionMass A (bad j) i) h
    have h₁ := sum_le_sum hmax
    rw [sum_const,nsmul_eq_mul] at h₁
    have h₂ : 0 ≤ collisionMass A (bad j) i := sum_nonneg fun _ _ => by positivity
    apply le_add_of_nonneg_of_le zero_le_one
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> positivity) hj)
    rw [ite_eq_right (ne_of_mem_of_not_mem hj hi).symm, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (show (t.card:ℝ) ≤ 4 by exact_mod_cast ht) h₂]
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma noMass_insert_sum {U : Finset I} {E : ℝ} (hE : 0 ≤ E)
    (hp : ∀ P ∈ A,Prime P) (hF : ∀ P ∈ A,Fintype.card (F P) = Ideal.absNorm P)
    (hc : ∀ P ∈ A,∀ i ∈ U,∀ j ∈ U,y i P = y j P → bad j i P)
    (he : ∀ j ∈ U, (∑ i ∈ U, if i = j then 0 else Real.exp
      (8*collisionMass A (bad j) i)) ≤ U.card * E)
    (hs : t ⊆ U) (ht : t.card ≤ 4) :
    (∑ i ∈ U,noMass A y (insert i t)) ≤ noMass A y t * momentCost A U E := by
  have h₀ : 0 ≤ noMass A y t := (noHitMass_bounds (unitTargets t y) A).1
  have h₁ := (primeDensity_pos hp).le
  let f (i j) := if i = j then 0 else Real.exp (8*collisionMass A (bad j) i)
  have hf (i j) : 0 ≤ f i j := by unfold f; split <;> positivity
  have h₃ : (t.card:ℝ) ≤ 4 := by exact_mod_cast ht
  apply le_trans (b := ∑ i ∈ U, ((if i ∈ t then noMass A y t else 0) +
      noMass A y t * primeDensity A * (1 + ∑ j ∈ t, f i j)))
  · refine sum_le_sum fun i hi => ?_
    split
    · rename_i h
      rw [insert_eq_of_mem h]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h₀ h₁)
        (add_nonneg zero_le_one (sum_nonneg fun j _ => hf i j)))
    · rename_i h
      rw [zero_add]
      exact (noMass_insert hp hF i t (fun P hP j hj => hc P hP i hi j (hs hj))).trans
        (mul_le_mul_of_nonneg_left (collision_exp ht i h) (mul_nonneg h₀ h₁))
  · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
      sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm]
    have h₄ : (∑ j ∈ t,∑ i ∈ U,f i j) ≤ 4 * ((U.card:ℝ)*E) :=
      (sum_le_sum fun j hj => he j (hs hj)).trans (by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h₃ (by positivity))
    exact (add_le_add (mul_le_mul_of_nonneg_right h₃ h₀)
      (mul_le_mul_of_nonneg_left (add_le_add_right h₄ _) (mul_nonneg h₀ h₁))).trans_eq
      (by unfold momentCost; ring)

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] [DecidableEq I] in
lemma unitAvoids_binary (A : Finset (Ideal O)) (x : Ω → ∀ P,F P)
    (y : I → ∀ P,F P) (u : Ω) (i : I) :
    unitAvoids A x y u i = 0 ∨ unitAvoids A x y u i = 1 := by
  by_cases h : ∀ P ∈ A, x u P ≠ y i P
  · exact Or.inr (prod_eq_one fun P hP => by simp [h P hP])
  push Not at h
  obtain ⟨P,hP,h⟩ := h
  exact Or.inl (prod_eq_zero hP (by simp [h]))

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
private lemma binary_insert (A : Finset (Ideal O)) (x : Ω → ∀ P,F P)
    (y : I → ∀ P,F P) (u : Ω) (i : I) (t : Finset I) :
    unitAvoids A x y u i * (∏ j ∈ t, unitAvoids A x y u j) =
    ∏ j ∈ insert i t, unitAvoids A x y u j := by
  by_cases h : i ∈ t
  · rw [insert_eq_of_mem h]
    rcases unitAvoids_binary A x y u i with hi | hi
    · rw [prod_eq_zero h hi,mul_zero]
    · rw [hi,one_mul]
  · exact (prod_insert h).symm

theorem fourth_moment {U : Finset I} {E : ℝ} (hE : 0 ≤ E)
    (hb : Budget a R₀) (hR : 1 ≤ R) (hA : A ⊆ oneDegreeBand K R₀ R)
    (hF : ∀ P ∈ A, Fintype.card (F P) = Ideal.absNorm P)
    (hw : ∀ u ∈ S,0 ≤ w u) (hε : ε ≤ 1/R^a)
    (h : ∀ d ⊆ A,logCost d ≤ 4*a*R → CRTApprox S w F x d ε)
    (hc : ∀ P ∈ A,∀ i ∈ U,∀ j ∈ U,y i P = y j P → bad j i P)
    (he : ∀ j ∈ U, (∑ i ∈ U, if i = j then 0 else Real.exp
      (8*collisionMass A (bad j) i)) ≤ U.card * E) :
    (∑ u ∈ S,w u * (∑ i ∈ U, unitAvoids A x y u i)^4) ≤ 2 * momentCost A U E ^ 4 := by
  have hp (P) (hP : P ∈ A) := prime_of_prime_norm K ((mem_oneDegreeBand K).mp (hA hP)).1
  let f := unitAvoids A x y
  let B := momentCost A U E
  have hB : 0 ≤ B := by have := primeDensity_pos hp; unfold B momentCost; positivity
  have haux (n : ℕ) : ∀ t ⊆ U,t.card + n ≤ 4 →
      (∑ u ∈ S,w u * (∏ j ∈ t, f u j) * (∑ i ∈ U,f u i)^n) ≤
        2 * noMass A y t * B^n := by
    induction n with
    | zero =>
      intro t _ ht
      simpa only [pow_zero,mul_one] using sieve_targets hb hR hA hF hw hε h y
        (show t.card ≤ 4 from ht)
    | succ n ih =>
      intro t hs ht
      have h₁ (i) (hi : i ∈ U) := ih (insert i t) (insert_subset hi hs)
        (by have := card_insert_le i t; omega)
      have h₂ (u : Ω) : w u * (∏ j ∈ t,f u j) * (∑ i ∈ U,f u i)^(n+1) =
          ∑ i ∈ U,w u * (∏ j ∈ insert i t, f u j) * (∑ j ∈ U,f u j)^n := by
        rw [pow_succ,← mul_assoc,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← binary_insert A x y u i t]
        ring
      simp_rw [h₂]
      rw [sum_comm]
      apply (sum_le_sum h₁).trans
      rw [← sum_mul,← mul_sum,pow_succ]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (noMass_insert_sum hE hp hF hc he hs (by omega)) (by norm_num : (0:ℝ) ≤ 2))
        (pow_nonneg hB n)).trans_eq (by unfold B; ring)
  have h₀ : noMass A y (∅ : Finset I) = 1 := by
    simp [noMass,noHitMass,unitTargets]
  simpa only [prod_empty,mul_one,h₀] using haux 4 ∅ (empty_subset _) (by simp)

end Residues

lemma oneDegree_density : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
    primeDensity (oneDegreePrimes K R) * R ≤ C := by
  obtain ⟨c,_,hc⟩ := mertens_oneDegree K
  refine ⟨Real.exp c,Real.exp_pos _,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with R hr hR
  have he : primeDensity (oneDegreePrimes K R) ≤ Real.exp
      (∑ P ∈ oneDegreePrimes K R,-(1/(Ideal.absNorm P:ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro P hP
      have ht : (1:ℝ) < P.absNorm := by
        exact_mod_cast ((mem_oneDegreePrimes K).mp hP).1.one_lt
      exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ht.le |>.trans (by simp))
    · intro P _
      rw [sub_eq_add_neg,add_comm]
      exact Real.add_one_le_exp _
  apply (mul_le_mul_of_nonneg_right he hR.le).trans
  rw [sum_neg_distrib,← Real.exp_log hR,← Real.exp_add,Real.exp_log hR,Real.exp_le_exp]
  linarith [(abs_le.mp hr).1]

lemma density_bound (hp : ∀ P ∈ A,Prime P) : primeDensity A ≤ 1 := by
  apply prod_le_one₀
  · intro P hP
    have ht : (1:ℝ) < P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ht.le |>.trans (by simp))
  · exact fun _ _ => sub_le_self _ (by positivity)

lemma density_anti {B : Finset (Ideal O)} (hp : ∀ P ∈ B,Prime P) (h : A ⊆ B) :
    primeDensity B ≤ primeDensity A := by
  have h₁ : primeDensity B = primeDensity (B \ A) * primeDensity A :=
    (prod_sdiff h).symm
  rw [h₁]
  exact mul_le_of_le_one_left (primeDensity_pos (fun P hP => hp P (h hP))).le
    (density_bound (fun P hP => hp P (mem_sdiff.mp hP).1))

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

open ConeSelection

variable {Y T m h d l r n B H : ℕ} {z : O} {δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def classes (R : ℝ) := oneDegreePrimes K R \ q.selFixed

lemma class_mem {P : Ideal O} (hP : P ∈ classes q R) :
    Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp R ∧ P ∉ frozenFactors m := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hP
  obtain ⟨h₃,h₄⟩ := (mem_oneDegreePrimes K).mp h₁
  exact ⟨prime_of_prime_norm K h₃,h₄,fun hp => h₂ (mem_union_left _ hp)⟩

lemma classes_bound {L : ℝ} (hb : Budget a R₀) {D : ℝ} (he : primeDensity (oneDegreePrimes K R) * R ≤ D)
    (hL : L = Real.log (shellX T : ℝ)) (hR : 8*a*R = L) (hr : 0 < R) :
    primeDensity (classes q R) ≤ D * (8*a) * dedekindZeta_residue K * q.density := by
  have ha : 0 < a := hb.pos
  have hκ := dedekindZeta_residue_pos K
  have hη : 0 < splitEta q.D := splitEta_pos q.D_prime
  have hρ : 0 < primeDensity (frozenFactors m) :=
    primeDensity_pos fun _ h => frozenFactor_prime h
  have h₁ : primeDensity q.selFixed = primeDensity (frozenFactors m) * splitEta q.D := by
    rw [selFixed,primeDensity,prod_union (q.selHalf_frozen true)]
    exact congrArg (fun x => primeDensity (frozenFactors m) * x) (primeDensity_omitted q.φ
      (fun p => q.D_prime _ p.property) (fun p => (q.hS _ (q.hD p.property)).2.1))
  have h₂ : primeDensity (classes q R) * primeDensity q.selFixed ≤
      primeDensity (oneDegreePrimes K R) := by
    have hp (P) (hP : P ∈ classes q R ∪ q.selFixed) : Prime P :=
      (mem_union.mp hP).elim (fun h => (class_mem q h).1) (q.selFixed_prime P)
    rw [primeDensity,primeDensity,← prod_union (show Disjoint (classes q R) q.selFixed from
      disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))]
    apply density_anti hp
    intro P hP
    by_cases hf : P ∈ q.selFixed
    · exact mem_union_right _ hf
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hP,hf⟩)
  rw [h₁] at h₂
  have hf : frozenDensityFactor m = (primeDensity (frozenFactors m))⁻¹ /
      dedekindZeta_residue K :=
    (eq_div_iff hκ.ne').mpr ((mul_comm _ _).trans (primeDensity_frozen _))
  rw [q.density_eq,hf,← hL,← hR]
  apply le_trans _ (le_of_eq (show D / (primeDensity (frozenFactors m) * splitEta q.D * R) =
      D * (8*a) * dedekindZeta_residue K *
        ((primeDensity (frozenFactors m))⁻¹ / dedekindZeta_residue K /
          (splitEta q.D * (8*a*R))) from by field_simp))
  rw [le_div_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₂ hr.le).trans he

def shifts (m : ℕ) (z : O) (b e : Fin 6) (i : ℤ × ℤ) :=
  displacement z (positions realPeriod) b e (unitScale m i:O)

def targets (j b e : Fin 6) (i : ℤ × ℤ) (P : Ideal O) : SelField P :=
  -selRes P (shifts m z b e i + shiftedPosition z q.b₀ j)

lemma targets_eq {P : Ideal O} (hp : Prime P) (hz : z ∉ P)
    {j b e : Fin 6} (he : b ≠ e) {i i' : ℤ × ℤ}
    (heq : targets q j b e i P = targets q j b e i' P) :
    unitCongruence m i' i P := by
  rw [targets,targets,neg_inj,selRes_eq hp] at heq
  have heq' : z * ((positions realPeriod e - positions realPeriod b) *
      ((unitScale m i:O) - (unitScale m i':O))) ∈ P := by
    convert heq using 1
    unfold shifts displacement
    ring
  have hh := ((Ideal.isPrime_of_prime hp).mem_or_mem heq').resolve_left hz
  obtain ⟨u,hu⟩ := positions_units realPeriod period_equation b e he
  rw [← hu] at hh
  simpa [unitCongruence] using P.mul_mem_left (↑u⁻¹ : O) hh

lemma classes_band (q : ConeSelection (freezeStep Y) z ε δ c C T h S) (hY : Real.exp R₀ ≤ Y) :
    classes q R ⊆ oneDegreeBand K R₀ R := by
  intro P hP
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp hP).1,fun h₁ => (class_mem q hP).2.2 ?_⟩
  have h₂ := ((mem_oneDegreePrimes K).mp h₁).2.trans hY
  exact frozenFactor_of_norm (class_mem q hP).1 (by exact_mod_cast h₂)

lemma classes_crt (hd : 0 < d) (hl : 0 < l) (hh : geoConst K * H ≤ B)
    (hq : Real.exp (4*a*R) * splitB q.D * q.lattice.index < (H:ℝ)^6)
    (h₁ : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ 1/R^a)
    (I : Finset (Ideal O)) (hI : I ⊆ classes q R) (hs : logCost I ≤ 4*a*R) :
    CRTApprox (q.selSamples d l r) (q.selPay d) SelField selBase I (1/R^a) := by
  have hp (P) (hP : P ∈ I) := (class_mem q (hI hP)).1
  refine q.selCRT hp (disjoint_left.mpr (fun _ h => (mem_sdiff.mp (hI h)).2))
    hd hl hh ?_ h₁
  have h₂ : (∏ P ∈ I, (Ideal.absNorm P:ℝ)) ≤ Real.exp (4*a*R) := by
    apply le_trans _ (Real.exp_le_exp.mpr hs)
    rw [logCost,Real.exp_sum]
    apply le_of_eq
    exact prod_congr rfl fun P hP => (Real.exp_log (Nat.cast_pos.mpr
      (absNorm_pos (hp P hP).ne_zero))).symm
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    h₂ (Nat.cast_nonneg (α := ℝ) (splitB q.D))) (Nat.cast_nonneg (α := ℝ) q.lattice.index)) hq
  exact_mod_cast ht

def rowBound (m T : ℕ) : Prop :=
  ∀ i ∈ unitSquare m T, ∀ A : Finset (Ideal O),
    (∀ P ∈ A, Prime P ∧ P ∉ frozenFactors m) →
      (∑ j ∈ unitSquare m T, if j = i then 0 else
        Real.exp (8*collisionMass A (unitCongruence m i) j)) ≤
        (unitSquare m T).card * Real.exp 1

lemma rowBound_eventually :
    ∀ᶠ Y : ℕ in atTop, ∀ᶠ T : ℕ in atTop, rowBound (freezeStep Y) T := by
  filter_upwards [unit_collision_moment (by norm_num : (0:ℝ)<8)
    (by norm_num : (0:ℝ)<1/40)] with Y hY
  filter_upwards [hY] with T hT i hi A hA
  have h₁ := hT i hi A hA
  rw [expect_eq_sum_div_card,show (5:ℝ)*8*(1/40)=1 by norm_num,
    div_le_iff₀' (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))] at h₁
  exact h₁

lemma actual_classes (q : ConeSelection (freezeStep Y) z ε δ c C T h S)
    (hb : Budget a R₀) (hR : 1 ≤ R) (hY : Real.exp R₀ ≤ Y)
    (hz : z ≠ 0) (hZ : nrm z ≤ Y) (hd : 0 < d) (hl : 0 < l)
    (hh : geoConst K * H ≤ B)
    (hq : Real.exp (4*a*R) * splitB q.D * q.lattice.index < (H:ℝ)^6)
    (h₁ : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ 1/R^a)
    (hw : rowBound (freezeStep Y) T) (j b e : Fin 6) (he : b ≠ e) :
    (∑ u ∈ q.selSamples d l r,q.selPay d u * (∑ i ∈ unitSquare (freezeStep Y) T,
      unitAvoids (classes q R) selBase (targets q j b e) u i)^4) ≤
      2 * momentCost (classes q R) (unitSquare (freezeStep Y) T) (Real.exp 1)^4 := by
  refine fourth_moment (bad := unitCongruence (freezeStep Y)) (Real.exp_pos _).le
    hb hR (classes_band q hY) (fun _ hP => selField_card (class_mem q hP).1)
    (fun u _ => q.selPay_nonneg _ u) le_rfl (classes_crt q hd hl hh hq h₁) ?_ ?_
  · intro P hP i _ i' _
    have hp := class_mem q hP
    exact targets_eq q hp.1 (fun h => hp.2.2 (frozenFactor_of_mem hz hZ hp.1 h)) he
  · exact fun i hi => hw i hi _ (fun _ hP => ⟨(class_mem q hP).1,(class_mem q hP).2.2⟩)

lemma unit_dom (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^6)
    (j b e : Fin 6) (i : ℤ × ℤ) (hv : ht (shifts m z b e i) ≤ d)
    (u : O × CubeDraw l r) (hu : selPoint u ∈ slideCell h d q.n) :
    q.F n j (selCenter n u + gridMap n (shifts m z b e i)) ≤
      unitAvoids (classes q R) selBase (targets q j b e) u i := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    apply (slideCell_inj q.n hn).mono
    intro x hx
    rw [SetLike.mem_coe] at hx
    exact slideCell_mem.mpr fun k => by have := coneCell_mem.mp hx k; omega
  rcases q.F_indicator hi j (selCenter n u + gridMap n (shifts m z b e i)) with hf|hf
  · rw [hf]
    rcases unitAvoids_binary (classes q R) selBase (targets q j b e) u i with h|h <;> simp [h]
  rw [hf]
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero (hf.trans_ne one_ne_zero)
  change (if gridMap n t = _ then q.P j t else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : t ∈ q.hits j := mem_filter.mpr ⟨ht,he⟩
    have ht' : t ∈ slideCell h 0 q.n := by simpa [slideCell_mem,coneCell_mem,cell] using ht
    have hv' : t - shifts m z b e i ∈ slideCell h d q.n := by simpa using slideCell_sub ht' hv
    have htu : t - shifts m z b e i = selPoint u :=
      slideCell_inj q.n hn hv' hu (by rw [map_sub,heq,add_sub_cancel_right]; rfl)
    refine le_of_eq (prod_eq_one fun P hP => ?_).symm
    have hp := class_mem q hP
    have hne : selBase u P ≠ targets q j b e i P := by
      intro h₁
      rw [selBase,targets,← add_eq_zero_iff_eq_neg,← map_add,selRes_zero hp.1,
        ← htu,← add_assoc,sub_add_cancel] at h₁
      exact q.selPrime_avoids hc hp.1 (hp.2.1.trans_lt hr) j hh h₁
    simp [hne]
  · contradiction

def shiftedSum (n : ℕ) (j b e : Fin 6) (x : Γ n) :=
  ∑ i ∈ unitSquare m T, q.F n j (x + gridMap n (shifts m z b e i))

lemma shift_dom [Fintype (Γ n)] (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^6)
    (hd : 0 < d) (hl : 0 < l) (j b e : Fin 6)
    (hv : ∀ i ∈ unitSquare m T, ht (shifts m z b e i) ≤ d) :
    (∑ x, shiftedSum q n j b e x ^ 4) ≤
      q.selPrice d l r * ∑ u ∈ q.selSamples d l r,q.selPay d u *
        (∑ i ∈ unitSquare m T,unitAvoids (classes q R) selBase (targets q j b e) u i)^4 := by
  let f := shiftedSum q n j b e
  let g (u : O × CubeDraw l r) := if selPoint u ∈ slideCell h d q.n then
    f (selCenter n u) else 0
  have h₁ (u) (_ : u ∈ q.selSamples d l r) (hu : u.1 + cubeSum u.2 ∈ slideCell h d q.n)
      (_ : u.1 + cubeSum u.2 ∈ q.lattice) : f (selCenter n u) = g u := (ite_eq_left hu).symm
  have h₂ (x : Γ n) (_ : x ∈ univ) (hx : x ∉ q.selCenters d n) : shiftedSum q n j b e x ^ 4 = 0 := by
    have he : shiftedSum q n j b e x = 0 := by
      refine sum_eq_zero fun i hi => q.sel_outside j x hx (hv i hi) ?_
      exact unitPool_lattice (splitTuple q.φ) m T z _ starO_position b e _
        (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [he,zero_pow (by decide : 4 ≠ 0)]
  rw [← sum_subset (subset_univ (q.selCenters d n)) h₂]
  refine (q.sel_dom f g h₁ hn hl hd (fun x => x^4) (fun x => by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (q.selPrice_pos hd).le
  intro u _
  apply mul_le_mul_of_nonneg_left _ (q.selPay_nonneg _ _)
  dsimp only [g]
  split
  · rename_i hu
    have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
      apply (slideCell_inj q.n hn).mono
      intro x hx
      exact slideCell_mem.mpr fun k => by have := coneCell_mem.mp hx k; omega
    refine pow_le_pow_left₀ (sum_nonneg fun i _ => ?_) (sum_le_sum fun i hi =>
      unit_dom q hn hc hr j b e i (hv i hi) u hu) 4
    rcases q.F_indicator hi j (selCenter n u + gridMap n (shifts m z b e i)) with h|h <;> simp [h]
  · rw [zero_pow (by decide : 4 ≠ 0)]
    positivity

lemma cost_normalized {D : ℝ} (hU : 1 ≤ (unitSquare m T).card * q.density)
    (hD : primeDensity (classes q R) ≤ D * q.density) :
    momentCost (classes q R) (unitSquare m T) (Real.exp 1) / (unitSquare m T).card ≤
      (4 + D*(1+4*Real.exp 1)) * q.density := by
  have hu : 0 < ((unitSquare m T).card:ℝ) := by rw [unitSquare_card]; positivity
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hu.le)
    (show 0 ≤ 1+4*Real.exp 1 by positivity)
  rw [div_le_iff₀ hu,momentCost]
  linarith only [hU,hh]

lemma normalized (q : ConeSelection (freezeStep Y) z ε δ c C T h S)
    [Fintype (Γ n)] (hb : Budget a R₀) (hR : 1 ≤ R) (hY : Real.exp R₀ ≤ Y)
    (hz : z ≠ 0) (hZ : nrm z ≤ Y) (hd : 0 < d) (hl : 0 < l)
    (hh : geoConst K * H ≤ B)
    (hq : Real.exp (4*a*R) * splitB q.D * q.lattice.index < (H:ℝ)^6)
    (h₁ : (24*B / (l:ℝ))^r * (H:ℝ)^6 ≤ 1/R^a)
    (hw : rowBound (freezeStep Y) T) (j b e : Fin 6) (he : b ≠ e)
    (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^6)
    (hv : ∀ i ∈ unitSquare (freezeStep Y) T, ht (shifts (freezeStep Y) z b e i) ≤ d)
    (hT : 0 < T) (hε : 0 < ε) (hε' : ε ≤ 1/1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel (freezeStep Y)) q.D))
    (hn' : (n:ℝ) ≤ 1001/1000 * h)
    (hsize : (h:ℝ) + 2*(d+(r:ℝ)*l) ≤ 11/10 * n)
    (hU : 1 ≤ (unitSquare (freezeStep Y) T).card * q.density)
    {D : ℝ} (hD : primeDensity (classes q R) ≤ D*q.density) :
    (∑ x, (𝔼 i ∈ unitSquare (freezeStep Y) T,
      q.F n j (x + gridMap n (shifts (freezeStep Y) z b e i)))^4) ≤
      (2 * (4+D*(1+4*Real.exp 1))^4) * totalMass (q.F n) * q.density^3 := by
  let M := momentCost (classes q R) (unitSquare (freezeStep Y) T) (Real.exp 1)
  let u := ((unitSquare (freezeStep Y) T).card:ℝ)
  let W := q.selPrice d l r
  let D' := 4 + D*(1+4*Real.exp 1)
  have hu : 0 < u := by unfold u; rw [unitSquare_card]; positivity
  have hW : 0 < W := q.selPrice_pos hd
  have hm : 0 < M := by
    have hp := primeDensity_pos (fun P hP => (class_mem q (R := R) (P:=P) hP).1)
    unfold M momentCost
    positivity
  have hρ := q.density_pos hT
  have h₃ := mul_le_mul_of_nonneg_right (q.selPrice_card hj hsize) hρ.le
  have h₄ := q.F_mass_lower hT hε hε' hj hn'
  have h₅ : W * q.density ≤ totalMass (q.F n) := by
    unfold W
    linarith only [h₃,h₄,mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ n)))]
  have h₆ : M/u ≤ D'*q.density := cost_normalized q hU hD
  have h₇ : (∑ x,shiftedSum q n j b e x ^ 4) ≤ W*(2*M^4) :=
    (shift_dom q hn hc hr hd hl j b e hv).trans (mul_le_mul_of_nonneg_left
      (actual_classes q hb hR hY hz hZ hd hl hh hq h₁ hw j b e he) hW.le)
  simp only [expect_eq_sum_div_card,div_pow,← sum_div]
  calc
    _ ≤ W*(2*M^4)/u^4 := div_le_div_of_nonneg_right h₇ (by positivity)
    _ = W*2*(M/u)^4 := by ring
    _ ≤ W*2*(D'*q.density)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₆ 4) (by positivity)
    _ = (2*D'^4)*(W*q.density)*q.density^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₅ (by positivity)) (by positivity)

open WedgeGrid Real

lemma shift_inner (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ b e, ∀ i ∈ unitSquare m (scaleT t),
      ht (shifts m z b e i) ≤ inner t := by
  let a := positions realPeriod
  let f := fun p : Fin 6 × Fin 6 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.001)
  filter_upwards [scaleT_log,(tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop B),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ))]
    with t hT hz ht' b e i hi
  let W := exp (0.001*t^100)
  have hw : 0 < W := exp_pos _
  have hw' : 1 ≤ W := one_le_exp (by linarith)
  have hle : 2 * geoConst K * ‖emb (z*(a e-a b))‖ ≤ W :=
    (hB (Set.mem_range_self (b,e))).trans hz
  have hU : ‖emb (unitScale m i : O)‖ ≤ W := by
    refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun σ =>
      (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ hi) σ.embedding).trans ?_
    exact exp_le_exp.mpr (by linarith only [hT.2.2,ht'])
  have h' : ‖emb ((unitScale m i : O) - 1)‖ ≤ 2*W := by
    rw [emb_sub, emb_one]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  refine (ht_le_norm_emb _).trans ?_
  rw [shifts,displacement,emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  refine le_trans (le_of_eq (by unfold a; ring)) ((mul_le_mul_of_nonneg_right hle hw.le).trans ?_)
  unfold W
  rw [← exp_add]
  exact slide_floor (by linarith) (by linarith)

lemma unit_card (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop, t^101 ≤ ((unitSquare m (scaleT t)).card:ℝ) := by
  filter_upwards [scaleT_card hm,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 99 ≠ 0)).eventually
      (eventually_ge_atTop ((2 * unitIndexCost m)^2))] with t h ht hh
  have hc := unitIndexCost_pos hm
  have hl := pow_le_pow_left₀ (by positivity) h.1 2
  rw [Real.sq_sqrt (by positivity),div_pow,← pow_mul] at hl
  refine le_trans ?_ hl
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t^101)).trans_eq (by rw [← pow_add])

def radius (a : ℕ) (t : ℝ) := selLog t / (8*a)

lemma radius_atTop (ha : 0 < a) : Tendsto (radius a) atTop atTop :=
  selLog_atTop.atTop_div_const (by positivity)

set_option maxRecDepth 4096 in
lemma fit (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ radius a t ∧
      exp (radius a t) < (c*(8*(scaleT t:ℝ)))^6 ∧
      exp (-t^100) ≤ 1/(radius a t)^a ∧
      exp (4*a*radius a t) * shellBudget (scaleT t) < (baseBox t:ℝ)^6 := by
  filter_upwards [(radius_atTop ha).eventually (eventually_ge_atTop 1),upper_pos hc,
    selDiv_bounds (a:=1) (by norm_num),small_power (101*a),slide_price_budget,selLog_bounds,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ))]
    with t hr hu hd hp hs hl ht
  have he : 8*a*radius a t = selLog t := mul_div_cancel₀ _ (by positivity)
  have hr' : radius a t ≤ (a:ℝ)*radius a t :=
    le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.mpr ha)
  refine ⟨hr,lt_of_le_of_lt ?_ hu,?_,?_⟩
  · rw [← le_log_iff_exp_le (Nat.cast_pos.mpr hd.1)]
    linarith only [he,hr',hd.2.1,hr]
  · rw [exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ radius a t)
      (show radius a t ≤ t^101 by linarith only [hr,hr',he,hl.2.2]) a).trans ?_
    rw [← pow_mul]
    exact hp.2.trans (exp_le_exp.mpr (by linarith))
  · have hf : exp (0.9979*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
      (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hf 6))
    rw [← exp_add,← exp_nat_mul,exp_lt_exp,slideBudget]
    push_cast
    linarith only [he,hl.2.1,ht]

set_option maxHeartbeats 1000000 in
theorem shifted_fourth (hz : z ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 →
      0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (g : UnitGridChoice q)
        [Fintype (Γ g.n)] (j b e : Fin 6), b ≠ e →
      (∑ x, (𝔼 u ∈ unitPool (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (displacement z (positions realPeriod) b e u)))^4) ≤
          D * totalMass (q.F g.n) * q.density^3 := by
  obtain ⟨a,R₀,ha⟩ := exists_budget
  obtain ⟨D,hD,hde⟩ := oneDegree_density
  have hκ := dedekindZeta_residue_pos K
  have ha' := ha.pos
  refine ⟨2 * (4+D*(8*a)*dedekindZeta_residue K*(1+4*exp 1))^4,by positivity,?_⟩
  filter_upwards [rowBound_eventually,eventually_ge_atTop (nrm z),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp R₀))]
    with Y hw hZ hY ε δ c C hε hε' hδ hc
  have hm := freezeStep_pos Y
  filter_upwards [scaleT_atTop.eventually hw,(radius_atTop ha').eventually hde,
    fit ha' hc,scaleT_log,unit_card hm,density_floor (freezeStep Y) hz,
    shift_inner hm z,grid_volume hδ,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hw' hde' hf hT hu hd hs hv ht hK q g inst j b e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  have hh := inner_size ht hT.2.1 g.lo
  have hh' := hv (n := g.n) (by linarith only [g.lo,sq_nonneg (unitRoom (scaleT t))])
  have h₅ := classes_bound q ha hde' (show selLog t = _ from rfl)
    (show 8*a*radius a t = selLog t from mul_div_cancel₀ _ (by positivity))
    (zero_lt_one.trans_le hf.1)
  have heq (x : Γ g.n) :
      (𝔼 u ∈ unitPool (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (displacement z (positions realPeriod) b e u))) =
      (𝔼 i ∈ unitSquare (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (shifts (freezeStep Y) z b e i))) := by
    rw [expect_eq_sum_div_card,unitPool_card hm,expect_eq_sum_div_card,unitPool,
      sum_image (fun _ _ _ _ h => unitScale_injective hm (Units.ext h))]
    rfl
  simp_rw [heq]
  refine normalized q ha hf.1 hY hz hZ h₁ h₂ h₃ ?_ (h₄.trans hf.2.2.1) hw' j b e he
    (by omega) hc.le hf.2.1 (hs b e) hT.1 hε hε' g.level g.size hh' ?_ h₅
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fixed_level q) (exp_pos _).le).trans_lt hf.2.2.2
  · rw [mul_comm]
    exact (hd q).trans (mul_le_mul_of_nonneg_left hu (q.density_pos hT.1).le)

end Fourth
end
end Seven
end

