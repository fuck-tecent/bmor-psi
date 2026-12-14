import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanShift

noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset MeasureTheory Filter QuarticRanges AnalyticNumberTheory.AdditiveNumberTheory
open QuinticVaughanMinor (shifted_minor_arc)
open scoped Classical

/-- Vaughan's major arcs with a fixed large constant in the height. -/
def major (N R : ℕ) : Set ℝ :=
  Set.Ioc 0 1 ∩ ⋃ a : ℚ, ⋃ _ : a.den < N, {x | |x-(a:ℝ)| ≤ 1/(((R:ℝ)+1)*a.den)}

theorem measurable_major (N R : ℕ) : MeasurableSet (major N R) := by
  apply measurableSet_Ioc.inter <| MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    measurableSet_le (measurable_id.sub measurable_const).abs measurable_const

private theorem rational_minor {N R : ℕ} (hR : 0 < R) {x : ℝ} (hx : x ∈ Set.Ioc 0 1 \ major N R) :
    ∃ a : ℚ,N ≤ a.den ∧ a.den ≤ R ∧ |x-(a:ℝ)| ≤ 1/(a.den:ℝ)^2 := by
  obtain ⟨a,ha,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le x hR
  have hn : N ≤ a.den := by
    by_contra! hh
    apply hx.2
    exact ⟨hx.1,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨hh,ha⟩⟩⟩
  refine ⟨a,hn,hd,ha.trans ?_⟩
  have hq : (0:ℝ) < a.den := Nat.cast_pos.mpr a.pos
  apply one_div_le_one_div_of_le (by positivity)
  have hd' : (a.den:ℝ) ≤ R := by exact_mod_cast hd
  nlinarith only [mul_le_mul_of_nonneg_right hd' hq.le,hq.le]

def height (P W : ℝ) := ⌊cutoff P W⌋₊+1
def length (P : ℝ) := ⌊2*P⌋₊
def precision (P W : ℝ) := 1000*height P W*(length P)^3
def core (P W : ℝ) := major (length P) (precision P W)

theorem kernel_minor {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P W : ℝ,2 ≤ P → 0 ≤ W → W ≤ 288*P^(4+1/8:ℝ) →
      ∀ α ∈ Set.Ioc 0 1 \ core P W, ‖shortKernel P W α‖ ≤ C*P^(1+ε) := by
  obtain ⟨C,hC,hminor⟩ := shifted_minor_arc (A := 1000) hε (by norm_num)
  refine ⟨C*59*2^(7/8+ε),by positivity,?_⟩
  intro P W hP hW hspan α hα
  have hp : 0 < P := by linarith
  have hc0 : 0 ≤ cutoff P W := le_min hp.le (by positivity)
  let N := length P
  let H := height P W
  have hn : 1 ≤ H := by dsimp [H,height];omega
  have hH : H ≤ N := by
    have hi : (⌊cutoff P W⌋₊:ℝ) ≤ P := (Nat.floor_le hc0).trans (min_le_left ..)
    apply Nat.le_floor
    dsimp [H,height];push_cast;linarith
  have hprec : 0 < precision P W := by
    change 0 < 1000*H*N^3
    have : 0 < N := hn.trans hH
    positivity
  obtain ⟨a,hd,hd',happrox⟩ := rational_minor hprec hα
  let S := allowedShifts P W
  have hcut : ⌊cutoff P W⌋ ≤ (H:ℤ) := by
    dsimp only [H,height]
    have h := Int.natCast_floor_eq_floor hc0
    push_cast
    omega
  have hs {h} (hh : h ∈ S) : h.natAbs ≤ H ∧ h ≠ 0 := by
    obtain ⟨hne,hh⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    exact ⟨by omega,hne⟩
  have hh := hminor α a.num a.den N H S (sliceStart P) (sliceLength P) hn hH
    (fun h _ => by dsimp [sliceLength,N,length];omega) hs hd
    (show (a.den:ℝ) ≤ 1000*(H*N^3:ℕ) by
      have hd' : a.den ≤ 1000*H*N^3 := hd'
      exact_mod_cast (hd'.trans_eq (by ring))) a.reduced (by simpa [Rat.cast_def] using happrox)
  rw [kernel_as_slices]
  apply hh.trans
  have poweq : P^4*P^(1/8:ℝ)=P^(4+1/8:ℝ) := by
    rw [Real.rpow_add hp];norm_num
  have hh0 : (H:ℝ) ≤ 59*P^(1/8:ℝ) := by
    have hall : cutoff P W ≤ 58*P^(1/8:ℝ) := by
      refine (min_le_right ..).trans ((div_le_iff₀ (by positivity : 0<5*P^4)).mpr ?_)
      rw [←poweq] at hspan
      nlinarith only [hspan,mul_nonneg (pow_nonneg hp.le 4) (Real.rpow_nonneg hp.le (1/8))]
    have hfloor := Nat.floor_le hc0
    have hOne := Real.one_le_rpow (show 1 ≤ P by linarith) (by norm_num : (0:ℝ) ≤ 1/8)
    dsimp [H,height];push_cast;linarith
  have hn0 : (N:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  calc
    _ ≤ C*(59*P^(1/8:ℝ))*(2*P)^(7/8+ε) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hp.le]
      have he : P^(1/8:ℝ)*P^(7/8+ε)=P^(1+ε) := by rw [←Real.rpow_add hp];congr 1;ring
      linear_combination C*59*2^(7/8+ε)*he

/-- For an arbitrary finite tail of the paper's outer size, all of the
remaining off-diagonal mass lies on the explicit small-denominator arcs. -/
theorem outer_arc_step {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (B : Finset ι) (w : ι → ℂ) (φ : ι → ℤ)
      (P W : ℝ),2 ≤ P → 0 ≤ W → W ≤ 288*P^(4+1/8:ℝ) →
      (∀ u ∈ B, ∀ v ∈ B, |((φ u-φ v:ℤ):ℝ)| ≤ W) →
      let f := genExpSum w φ B
      (∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) (dyadic P) α*f α‖^2) ≤
        C*P^(1+ε)*(∫ α in (0:ℝ)..1,‖f α‖^2)+
        ∫ α in core P W, ‖shortKernel P W α‖*‖f α‖^2 := by
  obtain ⟨C,hC,hminor⟩ := kernel_minor hε
  refine ⟨C+2,by positivity,?_⟩
  intro ι B w φ P W hP hW hspan hs
  let f := genExpSum w φ B
  have hp : 0 < P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  have hC₁ := kernel_arc_bound P W f (continuous_genExpSum ..) _ (measurable_major ..)
    Set.inter_subset_left (show 0≤ C*P^(1+ε) by positivity) (hminor P W hP hW hspan)
  dsimp only
  rw [fifth_short_shift B w φ hp hs]
  have hm : 0 ≤ ∫ α in (0:ℝ)..1, ‖f α‖^2 := by
    apply intervalIntegral.integral_nonneg (by norm_num);intro α hα;positivity
  have hcard := (dyadic_card_bounds hP₁).2
  have hpow : P ≤ P^(1+ε) := (Real.rpow_one P).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hP₁ (by linarith))
  let I := ∫ α in (0:ℝ)..1, ‖f α‖^2
  let S := (∫ α in (0:ℝ)..1, shortKernel P W α*((‖f α‖^2 : ℝ):ℂ)).re
  let M := ∫ α in core P W, ‖shortKernel P W α‖*‖f α‖^2
  change S ≤ C*P^(1+ε)*I+M at hC₁
  change 0≤I at hm
  change cardinality P*I+S ≤ (C+2)*P^(1+ε)*I+M
  have hdiag : cardinality P*I ≤ (2*P^(1+ε))*I :=
    mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))) hm
  linarith only [hC₁,hdiag]

end KawadaWooley.QuinticVaughanShift
