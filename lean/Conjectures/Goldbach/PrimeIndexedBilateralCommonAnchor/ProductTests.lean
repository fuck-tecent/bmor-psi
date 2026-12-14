import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumTests
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ProductOrders

open Filter Topology Finset
namespace BilateralAnchor

abbrev specWindowArray := (d : specFrame) → ZMod d.M → ℝ

variable {j : Bool} {f g : specWindowArray} {s t : ℝ}

theorem specSingleTest.zero (j : Bool) : specSingleTest j (fun _ _ => 0) 0 := by
  intro m q _ b ε hε
  exact Eventually.of_forall fun d _ => by simp [specFrame.progression,specPrediction,hε.le]

theorem specSingleTest.add (hf : specSingleTest j f s) (hg : specSingleTest j g t) :
    specSingleTest j (fun d x => f d x + g d x) (s+t) := by
  intro m q _ b ε hε
  filter_upwards [hf m q b _ (half_pos hε), hg m q b _ (half_pos hε)] with d h₁ h₂ hq
  have he : d.progression (fun x => f d x + g d x) m b =
      d.progression (f d) m b + d.progression (g d) m b := by
    simp only [specFrame.progression,← add_div,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split <;> simp [add_mul]
  have hp : specPrediction (d.offset j) (s+t) m b =
      specPrediction (d.offset j) s m b + specPrediction (d.offset j) t m b := by
    simp only [specPrediction,Complex.ofReal_add,add_mul,add_div]
  rw [he,hp,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (h₁ hq) (h₂ hq)).trans_eq (add_halves _))

theorem specSingleTest.mul (hf : specSingleTest j f s) (c : ℝ) :
    specSingleTest j (fun d x => f d x * c) (s*c) := by
  intro m q _ b ε hε
  filter_upwards [hf m q b (ε/(|c|+1)) (by positivity)] with d h₁ hq
  have he : d.progression (fun x => f d x * c) m b = d.progression (f d) m b * c := by
    simp only [specFrame.progression,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split <;> simp [mul_right_comm]
  have hp : specPrediction (d.offset j) (s*c) m b = specPrediction (d.offset j) s m b * c := by
    unfold specPrediction
    push_cast
    ring
  rw [he,hp,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < |c|+1)).mp (h₁ hq))

theorem specSingleTest.sum {ι : Type*} (S : Finset ι)
    {F : ι → specWindowArray} {T : ι → ℝ} (h : ∀ i ∈ S, specSingleTest j (F i) (T i)) :
    specSingleTest j (fun d x => ∑ i ∈ S, F i d x) (∑ i ∈ S, T i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using specSingleTest.zero j
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem specSingleTest.table {F : ℕ → ℕ → ℕ → specWindowArray} {T : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ a b c, a+b+c ∈ Icc 1 10 → specSingleTest j (F a b c) (T a b c)) :
    specSingleTest j (fun d x => Cost.table (fun a b c => F a b c d x)) (Cost.table T) := by
  unfold Cost.table
  refine specSingleTest.sum _ (F := fun k d x =>
    ∑ a ∈ range (k+2), ∑ b ∈ range (k+1-a+1), F a b (k+1-a-b) d x) fun k hk => ?_
  refine specSingleTest.sum _ (F := fun a d x =>
    ∑ b ∈ range (k+1-a+1), F a b (k+1-a-b) d x) fun a ha => ?_
  refine specSingleTest.sum _ (F := fun b => F a b (k+1-a-b)) fun b hb => ?_
  simp only [mem_range] at hk ha hb
  exact h _ _ _ (mem_Icc.mpr (by omega))

end BilateralAnchor

open Filter Topology Finset
namespace BilateralAnchor

variable {j : Bool} {f g : specWindowArray} {s : ℝ}

theorem specFrame.progression_le (d : specFrame) (f g : ZMod d.M → ℝ) (m : ℤ)
    {q : ℕ} (b : ZMod q) {ε : ℝ} (h : ∑ x, |f x - g x| ≤ ε * d.M) :
    ‖d.progression f m b - d.progression g m b‖ ≤ ε := by
  have hM := (NeZero.pos d.M)
  rw [specFrame.progression,specFrame.progression,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum fun x _ => ?_).trans h)
  split
  · rw [← sub_mul,← Complex.ofReal_sub,norm_mul,norm_specWave,mul_one,Complex.norm_real,
      Real.norm_eq_abs]
  · simp

theorem specSingleTest.replace (hg : specSingleTest j g s)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in specAlmost, ∑ x, |f d x - g d x| ≤ ε * d.M) :
    specSingleTest j f s := by
  intro m q _ b ε hε
  filter_upwards [h _ (half_pos hε),hg m q b _ (half_pos hε)] with d hd h₁ hq
  exact (norm_sub_le_norm_sub_add_norm_sub _ (d.progression (g d) m b) _).trans
    ((add_le_add (d.progression_le _ _ _ _ hd) (h₁ hq)).trans_eq (add_halves _))

theorem specAlmost.basic : ∀ᶠ d in specAlmost,
    20 ≤ d.N ∧ ∀ j x, specIndex d j x ∈ rows d.N := by
  intro ε hε
  filter_upwards [twin_size,eventually_ge_atTop 20] with N h hN _
  refine ⟨∅,by simp; positivity,fun d hd ht _ => ?_⟩
  have hm := d.ready.2.2.1
  rw [hd] at hm
  refine ⟨by omega,fun j x => ?_⟩
  have he := h.2 d.M (by omega) d.t ht x.val (mem_range.mpr x.val_lt)
  cases j <;> simp only [specIndex,hd,Bool.false_eq_true,ite_true,ite_false]
  · exact he.1
  · exact he.2

theorem specAlmost.large {P : ℕ → Prop} (h : ∀ᶠ N in atTop, P N) :
    ∀ᶠ d in specAlmost, P d.N := by
  intro ε hε
  filter_upwards [h] with N hN _
  exact ⟨∅,by simp; positivity,fun _ hd _ _ => hd.symm ▸ hN⟩

end BilateralAnchor

open Filter Finset Topology
namespace BilateralAnchor.Cost

noncomputable def atomWindow (a b c : ℕ) (j : Bool) : specWindowArray :=
  fun d => specCut fun x =>
    if hN : 1 ≤ d.N then primeAtom d.N hN (specIndex d j x) a b c else 0

def atomTests : Prop := ∀ a b c, a+b+c ∈ Icc 1 10 →
  ∀ j, specSingleTest j (atomWindow a b c j) (sliceLambda a b c)

theorem atomTests.weighted (h : atomTests) (F : ℕ → ℕ → ℝ)
    (hF : ∀ a b : ℕ, a ≤ 10 → b ≤ 10 → |F a b| ≤ 100) (j : Bool) :
    specSingleTest j (fun d => specCut fun x => packet d.N (specIndex d j x) F)
      (table fun a b c => sliceLambda a b c * F a b) := by
  refine (specSingleTest.table (F := fun a b c d x => atomWindow a b c j d x * F a b)
    (T := fun a b c => sliceLambda a b c * F a b)
    (fun a b c hj => (h a b c hj j).mul (F a b))).replace ?_
  intro ε hε
  filter_upwards [specAlmost.basic,repeatedError_typical 0 j hε] with d hd he
  rw [pow_zero,one_mul] at he
  apply le_trans _ he
  refine sum_le_sum fun x _ => ?_
  have hN : 1 ≤ d.N := by have := hd.1; omega
  have hx := hd.2 j x
  have hn := hd.1
  simp only [rows,mem_Icc] at hx
  simp only [atomWindow,specCut,dite_eq_left hN]
  by_cases hi : specInner x
  · simp only [ite_eq_left hi]
    exact primeExpansion_diff hN (by omega) (by omega) hF
  · simp only [ite_eq_right hi,zero_mul,show table (fun _ _ _ => 0) = 0 from
      table_empty _ (by intros; rfl),sub_self,abs_zero]
    exact repeatedError_nonneg _ _

theorem atomTests.signed (h : atomTests) (j : Bool) :
    specSingleTest j (fun d => d.signed j) (signedMass sliceLambda) :=
  h.weighted _ (fun _ _ => signedWeight_le) j

theorem atomTests.loss (h : atomTests) (j : Bool) :
    specSingleTest j (fun d => d.lossWeight j) (Cost.loss sliceLambda) := by
  have he := h.weighted (fun a b => max 0 (-signedWeight a b))
    (fun _ _ => negativeWeight_le) j
  simp only [packet_loss] at he
  exact he

end BilateralAnchor.Cost

open Finset Filter Topology
namespace BilateralAnchor.Cost

theorem primeAtom_single {N n : ℕ} (hN : 1 ≤ N) (hn : specW N < n) (hu : n ≤ N) :
    primeAtom N hN n 0 0 1 = if n.Prime then Real.log N else 0 := by
  let d := actualBands N hN
  let i : Slots 0 0 1 := Sum.inr (Sum.inr 0)
  have he : (univ : Finset (Slots 0 0 1)) = {i} :=
    (eq_of_subset_of_card_le (subset_univ _) (by simp)).symm
  have hnr : n ≤ N^2 := hu.trans (le_self_pow₀ hN (by decide : 2 ≠ (0:ℕ)))
  have hi (k : Slots 0 0 1) : k = i := mem_singleton.mp (he ▸ mem_univ k : k ∈ ({i} : Finset _))
  have hs : d.tuples 0 0 1 n =
      if n.Prime then {fun _ => n} else ∅ := by
    ext x
    rw [d.mem,he,prod_singleton]
    by_cases hp : n.Prime
    · rw [ite_eq_left hp,mem_singleton]
      constructor
      · rintro ⟨_,hx⟩
        funext k
        rw [hi k]; exact hx
      · rintro rfl
        exact ⟨fun k => by rw [hi k]; exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hnr⟩,hp⟩,rfl⟩
    · simp only [ite_eq_right hp,notMem_empty,iff_false]
      exact fun h => hp (h.2 ▸ (d.slot_prime (h.1 i)).1)
  unfold primeAtom
  rw [hs]
  split <;> simp [fac]

theorem primeAtom_compare {N n : ℕ} (hN : 1 ≤ N) (hn : specW N < n) (hu : n ≤ N)
    (hl : N ≤ 8*n) {δ : ℝ} (hδ : 0 < δ)
    (hlog : Real.log 8 ≤ δ * (Real.log N - Real.log 8)) :
    |w n - primeAtom N hN n 0 0 1| ≤ δ * w n := by
  rw [primeAtom_single hN hn hu,w]
  split
  · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h₁ := Real.log_le_log hp (Nat.cast_le (α := ℝ) |>.mpr hu)
    have h₂ := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hN)
      (show (N:ℝ) ≤ 8*n by exact_mod_cast hl)
    rw [Real.log_mul (by norm_num) hp.ne'] at h₂
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    nlinarith
  · simp

theorem specW_small : ∀ᶠ N : ℕ in atTop, 8 * specW N ≤ N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 274/1000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 8,eventually_ge_atTop 1] with N he hn
  change (8 : ℝ) ≤ (N : ℝ) ^ (1 - 274/1000:ℝ) at he
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hm : (8 : ℝ) * (specW N:ℝ) ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (1-274/1000:ℝ) * (N : ℝ) ^ (274/1000:ℝ) :=
        mul_le_mul he (Nat.floor_le (Real.rpow_nonneg hp.le _))
          (Nat.cast_nonneg _) (by positivity)
      _ = N := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  exact_mod_cast hm

theorem atomTests.prime (h : atomTests) (j : Bool) :
    specSingleTest j (fun d => d.weight j) 1 := by
  have hs := h 0 0 1 (by decide) j
  rw [sliceLambda_single (by decide),Nat.cast_one] at hs
  apply hs.replace
  intro ε hε
  let B := specCoeffBound (.inl j)
  have hB : 0 ≤ B := specCoeffBound_nonneg _
  let δ := ε / (B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * B ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [specAlmost.basic,specAlmost.large specW_small,
    specAlmost.large (ht.eventually_ge_atTop (Real.log 8 / δ + Real.log 8))] with d h₁ h₂ h₃
  have hN := h₁.1
  have hp : 1 ≤ d.N := by omega
  have hlog : Real.log 8 ≤ δ * (Real.log d.N - Real.log 8) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (by linarith)
  have hm : (∑ x, d.weight j x) ≤ B * d.M :=
    (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d.M))).mp (d.weight_mass j)
  calc
    _ ≤ ∑ x, δ * d.weight j x := by
      refine sum_le_sum fun x _ => ?_
      have hx := h₁.2 j x
      simp only [rows,mem_Icc] at hx
      simp only [specFrame.weight_eq_cut,atomWindow,specCut,dite_eq_left hp]
      split
      · exact primeAtom_compare hp (by omega) (by omega) (by omega) hδ hlog
      · simp
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left hm hδ.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)

end BilateralAnchor.Cost

open Filter
namespace BilateralAnchor.Cost

def signedPeaks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ d in specAlmost, ∀ j, specPeakTest j ε B d

theorem atomTests.pointwise (h : atomTests) (hp : signedPeaks) :
    specPointwise sliceLambda :=
  ⟨fun j => ⟨h.prime j,h.signed j,h.loss j⟩,hp⟩

theorem atomTests.no_deficit (h : atomTests) (hp : signedPeaks) : ¬ deficitSequence :=
  no_deficit_of_pointwise sliceLambda_boxes (h.pointwise hp)

end BilateralAnchor.Cost
