import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part062

section
namespace DiAdditiveResearch.Arithmetic
open Real Set Complex MeasureTheory Filter HeathBrown1979
noncomputable section
open Classical

set_option maxHeartbeats 600000 in
def weightedFrequencySum (W : ℝ → ℂ) (h g i j : ℕ) (M Δ T : ℝ) (f : Bool) (U B : Finset ℕ) :=
  ∑ u∈U,∑ b∈B, if retainedMode M Δ T g (i,j) (orientedK f u) (orientedL f b) then
    frequencyCoeff f u * frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) (orientedK f u) (orientedL f b)
    else 0

set_option maxHeartbeats 600000 in
private theorem sum_int {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ) {a b : ℝ}
    (h : ∀ i∈S,IntervalIntegrable (F i) volume a b) :
    IntervalIntegrable (fun x => ∑ i∈S,F i x) volume a b := by
  have eq : (fun x => ∑ i∈S,F i x) = ∑ i∈S,F i := by funext x;simp only [Finset.sum_apply]
  rw [eq];exact IntervalIntegrable.sum S h

set_option maxHeartbeats 600000 in
theorem integrated_retained_cell (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g i j : ℕ) (hg : 0 < g)
    {M : ℝ} (hm : 0 < M) (Δ T : ℝ) (f : Bool) (U B : Finset ℕ) :
    IntervalIntegrable (maskedArithmeticRectangle W h g i j M Δ T · f U B) volume (M/2) (4*M) ∧
    (∫ x in (M/2)..(4*M),maskedArithmeticRectangle W h g i j M Δ T x f U B) =
      weightedFrequencySum W h g i j M Δ T f U B := by
  let R := (2:ℝ)^j
  let S := Finset.Icc 1 (weilDivisorLimit M h g)
  let F (u b : ℕ) (x : ℝ) := ∑ a∈S,(radialWeight i a:ℂ)*modeAt W h g a (orientedK f u) (orientedL f b) R x
  let P (u b : ℕ) := retainedMode M Δ T g (i,j) (orientedK f u) (orientedL f b)
  let Z (u b : ℕ) (x : ℝ) := if P u b then frequencyCoeff f u*F u b x else 0
  have hi (u b : ℕ) : IntervalIntegrable (Z u b) volume (M/2) (4*M) := by
    by_cases hp : P u b
    · simp only [Z,if_pos hp];apply IntervalIntegrable.const_mul
      exact sum_int S _ (fun a ha =>
        (modeAt_integrable W hW h g a hg (Finset.mem_Icc.mp ha).1 hm (by dsimp only [R];positivity) _ _).const_mul _)
    · simp only [Z,if_neg hp];exact intervalIntegrable_const
  have row (u : ℕ) : IntervalIntegrable (fun x => ∑ b∈B,Z u b x) volume (M/2) (4*M) :=
    sum_int B _ (fun b _ => hi u b)
  refine ⟨sum_int U _ (fun u _ => row u),?_⟩
  change (∫ x in (M/2)..(4*M),∑ u∈U,∑ b∈B,Z u b x) = _
  rw [intervalIntegral.integral_finsetSum (fun u _ => row u)]
  unfold weightedFrequencySum
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun b _ => hi u b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hp : P u b
  · change (∫ x in (M/2)..(4*M),Z u b x) = if P u b then _ else _
    simp only [Z,if_pos hp,intervalIntegral.integral_const_mul];rfl
  · change (∫ x in (M/2)..(4*M),Z u b x) = if P u b then _ else _
    simp [Z,hp]

set_option maxHeartbeats 600000 in
theorem integrated_cell_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (Δ H K : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → M^(2/3:ℝ) ≤ Δ → 1/2 ≤ H → 1/2 ≤ K →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤
      C*M^(2/3+5*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := retained_cell_power hn hn' he he' h
  refine ⟨C,hC,?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ)] with M bound hm
  intro g i j Δ H K hg hs hΔ hH hK W hW f U B hu hb hv hz
  have mpos := zero_lt_one.trans_le hm
  have ab : M/2 ≤ 4*M := by linarith
  have vi : IntervalIntegrable (windowBudget W) volume (M/2) (4*M) :=
    (((hW.continuous_deriv (by norm_num)).norm.continuousOn).add (hW.continuous.norm.continuousOn.div continuousOn_id
      (fun x hx => ne_of_gt (by linarith [hx.1] : 0<x)))).intervalIntegrable_of_Icc ab
  obtain ⟨bi,eq⟩ := integrated_retained_cell W hW h g i j (Nat.pos_of_mem_divisors hg) mpos Δ (M^ν) f U B
  rw [←eq]
  change _ ≤ _ * ∫ x in (M/2)..(4*M),windowBudget W x
  rw [←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm ab).trans
  apply intervalIntegral.integral_mono_on ab bi.norm (vi.const_mul _)
  intro x hx
  by_cases ex : ∃ u∈U,∃ b∈B,retainedMode M Δ (M^ν) g (i,j) (orientedK f u) (orientedL f b)
  · obtain ⟨u,uu,b,bb,ret⟩ := ex
    have Hp : 0 < H := by linarith
    have Kp : 0 < K := by linarith
    have uk : |((orientedK f u:ℤ):ℝ)| = (u:ℝ) := by cases f <;> simp [orientedK]
    have bl : |((orientedL f b:ℤ):ℝ)| = (b:ℝ) := by cases f <;> simp [orientedL]
    apply bound g i j (orientedK f u) (orientedL f b) Δ H K x hg hs hΔ hx hH hK _ _ _ _ ret W
      (hW.of_le (by norm_num)) U B f hu hb hv hz
    · rw [uk];linarith [(le_div_iff₀ Hp).mp (hv u uu).1]
    · rw [uk];linarith [(div_le_iff₀ Hp).mp (hv u uu).2]
    · rw [bl];linarith [(le_div_iff₀ Kp).mp (hz b bb).1]
    · rw [bl];linarith [(div_le_iff₀ Kp).mp (hz b bb).2]
  · have zero : maskedArithmeticRectangle W h g i j M Δ (M^ν) x f U B = 0 :=
      Finset.sum_eq_zero fun u uu => Finset.sum_eq_zero fun b bb => if_neg (fun hp => ex ⟨u,uu,b,bb,hp⟩)
    have xpos : 0 < x := by linarith [hx.1]
    rw [zero,norm_zero];dsimp only [windowBudget];positivity
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section
open Classical

set_option maxHeartbeats 600000 in
theorem actual_frequency_cap {h g i j : ℕ} {M Δ η T : ℝ} (hm : 1600 ≤ M) (hh : (h:ℝ) ≤ M)
    (hg : g ∈ h.divisors) (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g))
    (hΔ : 1 ≤ Δ) (he : η ≤ 1) {k : ℤ} (hk : k∈boxFrequencies (gridCutoff M Δ η g (i,j))) :
    k ≠ 0 ∧ k.natAbs ≤ ⌊M^6⌋₊ ∧ ∀ l,retainedMode M Δ T g (i,j) k l → l.natAbs ≤ ⌊M^6⌋₊ := by
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  have hm1 : 1 ≤ M := by linarith
  have mpos := zero_lt_one.trans_le hm1
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have gM : (g:ℝ) ≤ M := (by exact_mod_cast Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hh
  have area := (actual_box_scales hm1 hh hg0 hs).2.2
  have den : 1 ≤ 2*Real.pi*Δ := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hΔ
  have tM : M^η ≤ M := (Real.rpow_le_rpow_of_exponent_le hm1 he).trans_eq (Real.rpow_one _)
  have bound : gridCutoff M Δ η g (i,j) ≤ M^4 := by
    apply max_le (one_le_pow₀ hm1) _
    calc _ ≤ ((g:ℝ)*(2*A)*(2*R))*M := mul_le_mul (div_le_self (by dsimp only [A,R];positivity) den) tM (Real.rpow_nonneg mpos.le _) (by dsimp only [A,R];positivity)
         _ = 4*g*(A*R)*M := by ring
         _ ≤ 4*M*(200*M)*M := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left gM (by norm_num)) area (by dsimp only [A,R];positivity) (by positivity)) mpos.le
         _ ≤ M^4 := by nlinarith only [mul_le_mul_of_nonneg_right (show 800 ≤ M by linarith) (pow_nonneg mpos.le 3)]
  have mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
  have ab : |k| ≤ ⌊gridCutoff M Δ η g (i,j)⌋ := abs_le.mpr ⟨by omega,mem.2⟩
  have ku : |(k:ℝ)| ≤ M^4 := (by exact_mod_cast ab : |(k:ℝ)| ≤ (⌊gridCutoff M Δ η g (i,j)⌋:ℤ)).trans ((Int.floor_le _).trans bound)
  have k6 := ku.trans (pow_le_pow_right₀ hm1 (by decide : 4 ≤ 6))
  refine ⟨(Finset.mem_erase.mp hk).1,Nat.le_floor (by simpa only [Nat.cast_natAbs,Int.cast_abs] using k6),?_⟩
  intro l ret
  have lb := (lt_of_not_ge fun he => ret.1.2 (Or.inr (Or.inl he))).le
  change |(l:ℝ)| *g*R^2 ≤ 64*|(k:ℝ)| *M at lb
  have r1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have gr := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg0 : (1:ℝ) ≤ g) (one_le_pow₀ r1 : 1 ≤ R^2)
  apply Nat.le_floor
  rw [Nat.cast_natAbs,Int.cast_abs]
  calc |(l:ℝ)| ≤ |(l:ℝ)| *g*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left gr (abs_nonneg (l:ℝ))]
       _ ≤ 64*|(k:ℝ)| *M := lb
       _ ≤ 64*M^4*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ku (by norm_num)) mpos.le
       _ ≤ M^6 := by nlinarith only [mul_le_mul_of_nonneg_right (show 64 ≤ M by linarith) (pow_nonneg mpos.le 5)]

set_option maxHeartbeats 600000 in
theorem physical_signed_rows (W : ℝ → ℂ) (h g i j : ℕ) {M Δ η T : ℝ} (hm : 1600 ≤ M) (hh : (h:ℝ) ≤ M)
    (hg : g∈h.divisors) (hs : (i,j)∈radialGrid (weilDivisorLimit M h g)) (hΔ : 1 ≤ Δ) (he : η ≤ 1) :
    let S := boxFrequencies (gridCutoff M Δ η g (i,j))
    let N := ⌊M^6⌋₊
    let L (k : ℤ) := transverseCutoff M η (2^j) g i k
    (∑ k∈S,(2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l∈(Finset.Icc (-⌊L k⌋) ⌊L k⌋).filter (retainedMode M Δ T g (i,j) k),
      frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j) k l) =
    weightedFrequencySum W h g i j M Δ T false (signedRows S N false) (Finset.Icc 1 N) +
    weightedFrequencySum W h g i j M Δ T true (signedRows S N true) (Finset.Icc 1 N) := by
  dsimp only
  let S := boxFrequencies (gridCutoff M Δ η g (i,j))
  let N := ⌊M^6⌋₊
  let P := retainedMode M Δ T g (i,j)
  let L (k : ℤ) := Finset.Icc (-⌊transverseCutoff M η (2^j) g i k⌋) ⌊transverseCutoff M η (2^j) g i k⌋
  let F := frequencyBlock W h g i (weilDivisorLimit M h g) M (2^j)
  let Z (k : ℤ) := (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l∈(L k).filter (P k),F k l
  have cap (k : ℤ) (hk : k ∈ S) := actual_frequency_cap (T:=T) hm hh hg hs hΔ he hk
  have rows := signed_rows_total S N Z (fun k hk => ⟨(cap k hk).1,(cap k hk).2.1⟩)
  have row (f : Bool) : (∑ u∈signedRows S N f,Z (orientedK f u)) =
      weightedFrequencySum W h g i j M Δ T f (signedRows S N f) (Finset.Icc 1 N) := by
    unfold weightedFrequencySum
    apply Finset.sum_congr rfl
    intro u hu
    let k := orientedK f u
    obtain ⟨um,km⟩ := Finset.mem_filter.mp hu
    have cols := signed_cols_total (L k) (P k) (F k) f u N (Finset.mem_Icc.mp um).1
      (fun l _ hp => (cap k km).2.2 l hp) (fun l hp => by
        have nn : ¬0 ≤ (k:ℝ)*l := fun e => hp.1.2 (Or.inl e)
        exact_mod_cast lt_of_not_ge nn) (fun l hp => retained_transverse_mem (η:=η) (Nat.pos_of_mem_divisors hg) hp)
    change (2*(Real.pi:ℂ)*I*k)⁻¹*(∑ l∈(L k).filter (P k),F k l) = _
    rw [cols,Finset.mul_sum];apply Finset.sum_congr rfl
    intro b _
    by_cases pb : P k (orientedL f b)
    · change _ = if P k (orientedL f b) then _ else _;rw [if_pos pb,if_pos pb];rfl
    · change _ = if P k (orientedL f b) then _ else _;rw [if_neg pb,if_neg pb,mul_zero]
  exact rows.trans (congrArg₂ (·+·) (row false) (row true))
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter
noncomputable section
open Classical

def bandLabels (N : ℕ) := (Finset.range (Nat.log 2 N+1)) ×ˢ (Finset.univ : Finset Bool)
def bandFiber (U : Finset ℕ) (a : ℕ × Bool) := U.filter (fun u => subBand u = a)

theorem band_labels_bound {ν : ℝ} (hν : 0 < ν) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ M : ℝ, 3 ≤ M → ((bandLabels ⌊M^6⌋₊).card:ℝ) ≤ L*M^ν := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨2*(2+8/(ν*Real.log 2)),by positivity,?_⟩
  intro M hm
  have hm0 : 0 ≤ M := by linarith
  have ht : 2/(1:ℝ) ≤ M^3 := by norm_num; nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ M by linarith) (pow_nonneg hm0 2),sq_nonneg (M-1),hm]
  have hb := (mask_log_cost hν hm (pow_nonneg hm0 6) le_rfl (by norm_num : (0:ℝ)<1) ht).1
  have lg : Nat.log 2 ⌊M^6⌋₊ ≤ Nat.log 2 ⌊2*M^6⌋₊ := Nat.log_mono_right (Nat.floor_mono (by linarith [pow_nonneg hm0 6]))
  simp only [bandLabels,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_assoc,mul_comm (_+1) 2];apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ hb
  exact_mod_cast (show Nat.log 2 ⌊M^6⌋₊+1 ≤ Nat.log 2 ⌊2*M^6⌋₊+1+1 by omega)

theorem weighted_band_partition (W : ℝ → ℂ) (h g i j : ℕ) (M Δ T : ℝ) (f : Bool) (U B : Finset ℕ)
    (N : ℕ) (hu : ∀ u∈U,u ≤ N) (hb : ∀ b∈B,b ≤ N) :
    weightedFrequencySum W h g i j M Δ T f U B =
      ∑ a∈bandLabels N, ∑ c∈bandLabels N, weightedFrequencySum W h g i j M Δ T f (bandFiber U a) (bandFiber B c) := by
  have mem {u : ℕ} (h : u ≤ N) : subBand u ∈ bandLabels N := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) h)),Finset.mem_univ _⟩
  unfold weightedFrequencySum
  rw [←Finset.sum_fiberwise_of_maps_to (g:=subBand) (t:=bandLabels N) (fun u uu => mem (hu u uu))]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.sum_comm (s:=bandLabels N)]
  apply Finset.sum_congr rfl;intro u _
  exact (Finset.sum_fiberwise_of_maps_to (g:=subBand) (t:=bandLabels N) (fun b bb => mem (hb b bb)) _).symm

theorem signed_box_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) (h : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (Δ : ℝ), g∈h.divisors →
    (i,j) ∈ radialGrid (weilDivisorLimit M h g) → M^(2/3:ℝ) ≤ Δ →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (f : Bool) (U B : Finset ℕ),
    U ⊆ Finset.Icc 1 ⌊M^6⌋₊ → B ⊆ Finset.Icc 1 ⌊M^6⌋₊ →
    ‖weightedFrequencySum W h g i j M Δ (M^ν) f U B‖ ≤ D*M^(2/3+9*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨C,hC,main⟩ := integrated_cell_power hn hn' he he' h
  obtain ⟨L,hL,lb⟩ := band_labels_bound hn
  refine ⟨L^2*C,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (3:ℝ)] with M bound hm
  intro g i j Δ hg hs hΔ W hW f U B hu hb
  let N := ⌊M^6⌋₊
  let S := bandLabels N
  let q := 2/3+5*ν/2+14*ε
  let E := C*M^q*cutoffVariation W M
  have hm0 : 0 < M := by linarith
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hp {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :=
    (Finset.mem_Icc.mp (sub (Finset.mem_filter.mp uu).1)).1
  have b1 (a : ℕ × Bool) : 1/2 ≤ bandScale a := by
    have v : (1:ℝ) ≤ 2^a.1 := one_le_pow₀ (by norm_num)
    unfold bandScale;split <;> linarith
  have rat {A : Finset ℕ} (sub : A ⊆ Finset.Icc 1 N) (a : ℕ × Bool) (u : ℕ) (uu : u∈bandFiber A a) :
      (u:ℝ)/bandScale a ∈ Icc (1:ℝ) (3/2) := by
    rw [←(Finset.mem_filter.mp uu).2];exact (subBand_ratio (hp sub a u uu)).2
  have cell (a c : ℕ × Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (bandFiber U a) (bandFiber B c)‖ ≤ E :=
    bound g i j Δ (bandScale a) (bandScale c) hg hs hΔ (b1 a) (b1 c) W hW f _ _ (hp hu a) (hp hb c) (rat hu a) (rat hb c)
  rw [weighted_band_partition W h g i j M Δ (M^ν) f U B N (fun u uu => (Finset.mem_Icc.mp (hu uu)).2) (fun b bb => (Finset.mem_Icc.mp (hb bb)).2)]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => cell a c))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc := lb M hm
  have pow := mul_le_mul hc hc (Nat.cast_nonneg _) (mul_nonneg hL (Real.rpow_nonneg hm0.le _))
  calc _ = ((bandLabels N).card:ℝ)*(bandLabels N).card*E := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right pow hE
       _ = _ := by
         have id : M^(2/3+9*ν/2+14*ε) = M^ν*M^ν*M^q := by
           rw [←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
         rw [id];dsimp only [E];ring
end
end DiAdditiveResearch.Arithmetic
end
