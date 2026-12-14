import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.OriginFactor
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjPoissonBasic
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjSharedPart
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualLine

/- OriginBand -/
section SourceOriginBand

namespace WangSieve.Origin
open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {β δ C D T V : ℝ} {M L : ℕ} {I : Finset ℕ} {F : Family} {a b : ℕ}
    {R : ℕ → ZPoint → ℝ}

def band (T : ℝ) (M L : ℕ) (V : ℝ) :=
  (rays (4*T^2) M L).filter fun u => V ≤ rayLength M L u ∧ rayLength M L u < 2*V

def term (I : Finset ℕ) (F : Family) (R : ℕ → ZPoint → ℝ) (a b : ℕ) (u : ZPoint) :=
  |(μ (a*b):ℝ)*R (a*b) u * pair I F a b u|

def Decays (T : ℝ) (M L : ℕ) (R : ℕ → ZPoint → ℝ) :=
  ∀ e : ℕ, 1 ≤ e → ∀ u ∈ rays (4*T^2) M L,
    |R e u| ≤ 100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u))

lemma Frame.on_band (h : Frame β δ C D T ((M:ℝ)*L)) (hM : 0 < M) (hL : 0 < L)
    (hv : 0 < V) (hv' : V ≤ 4*T^2)
    (ha : 1 ≤ a) (ha' : (a:ℝ) ≤ 2*T) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ 2*T)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hr : Decays T M L R) :
    (∑ u ∈ band T M L V, term I F R a b u) ≤
      100000 * budget β δ C D T ((M:ℝ)*L) * pairCost I F a b := by
  have hS : Shape (8*V^2/((M:ℝ)*L)) (band T M L V) := by
    rw [show 8*V^2=2*(2*V)^2 by ring]
    apply (shape_rays (by positivity) hM hL).subset
    intro u hu
    obtain ⟨h₁,_,h₃⟩ := mem_filter.mp hu
    obtain ⟨h₄,h₅,_⟩ := (mem_rays_iff (by positivity) hM hL).mp h₁
    exact (mem_rays_iff (by positivity) hM hL).mpr ⟨h₄,h₅,h₃.le⟩
  let m := min 1 ((M:ℝ)*L/((a:ℝ)*b*V))
  have hm : 0 ≤ m := by unfold m; positivity
  have hp : m*((a:ℝ)*b*V) ≤ M*L :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hmv : m*a*V ≤ M*L := by
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ m*a*V) hb1).trans
      (by convert hp using 1; ring)
  have hmw : m*b*V ≤ M*L := by
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ m*b*V) ha1).trans
      (by convert hp using 1; ring)
  refine h.both hv hv' ha ha' hb hb' hm (min_le_left _ _) hmv hmw hS hi hf ?_
  intro u hu
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hu
  refine (hr (a*b) (Nat.mul_pos ha hb) u h₁).trans ?_
  rw [Nat.cast_mul]
  unfold m
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h₂ (by positivity)))) (by norm_num)

end
end WangSieve.Origin

end SourceOriginBand

/- ProjBandDef -/
section SourceProjBandDef

namespace WangSieve
open Finset RPoint Origin
open scoped Classical
noncomputable section

def baseMass (T : ℝ) (I : Finset ℕ) (F : Family) (g a k e : ℕ) : ℝ :=
  ∑ x ∈ innerSet T I g a k e, rowEnergy (g*x) (F (g*x))

def bandPair (T : ℝ) (I : Finset ℕ) (F : Family) (g a k e1 e2 : ℕ) : ℝ :=
  (e2:ℝ)⁻¹ * baseMass T I F g a k e1 + (e1:ℝ)⁻¹ * baseMass T I F g a k e2

def bandEntry (β δ C T A V : ℝ) (g a e : ℕ) : ℝ :=
  let j := sharedLine g a
  let d := sharedLevel g a * e
  let Q := 2*T / ((g:ℝ)*e)
  let N := max ((j:ℝ)*d) (8*V^2/A) / ((j:ℝ)*d)
  psi j * (psi d * (C * (Q*N)^δ * (Q^2 + N^β)))

def bandWeight (T A V : ℝ) (g a b e0 e1 e2 : ℕ) : ℝ :=
  A/T^2 * |shareFactor g a b e0| * min 1 (T^2 / ((g:ℝ)*b*e1*e2*V))

def bandBudget (β δ C D T A : ℝ) : ℝ :=
  10000 * C * D^3 * (T*A)^(7*δ) * ampSize β T A

def BandScale : Prop :=
  ∀ {β δ C D T A V : ℝ} {g a b e0 e1 e2 : ℕ},
  Frame β δ C D T A → 0 < V → V ≤ 4*T^2 →
  0 < g → a ∈ g.divisors → b ∈ a.divisors → e0 ∈ (g/a).divisors →
  0 < e1 → 0 < e2 → (g:ℝ)*e1 ≤ 2*T →
  bandWeight T A V g a b e0 e1 e2 *
      ((e1:ℝ)/e2 * bandEntry β δ C T A V g a e1) ≤
    bandBudget β δ C D T A * (e2:ℝ)⁻¹

def BandSum : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ {β δ C D T V : ℝ} {M L : ℕ} {I : Finset ℕ} {F : Family}
    {g a b e0 k e1 e2 : ℕ},
    Frame β δ C D T ((M:ℝ)*L) → 0 < M → 0 < L → 0 < V → V ≤ 4*T^2 →
    (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) → NewOn I F →
    0 < g → a ∈ g.divisors → b ∈ a.divisors → e0 ∈ (g/a).divisors →
    0 < k → 0 < e1 → 0 < e2 →
    (∑ u ∈ band T M L V, |grouped T M L I F g a b e0 k e1 e2 u|) ≤
      B * bandBudget β δ C D T ((M:ℝ)*L) * bandPair T I F g a k e1 e2

end
end WangSieve

end SourceProjBandDef

/- ProjBandAvg -/
section SourceProjBandAvg

namespace WangSieve.Band
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

variable {h j g a : ℕ} [NeZero h]

def avg (G : RPoint h → ℝ) : ℝ :=
  (∑ z : RPoint h with Primitive z, G z) / mass h

lemma avg_re (F : RPoint h → ℂ) : (pavg F).re = avg (fun z => (F z).re) := by
  simp [pavg,cutoff,avg,sum_filter,Complex.re_sum,apply_ite Complex.re,div_eq_mul_inv]
  left
  field_simp [(mass_pos h).ne']

lemma avg_mono {F G : RPoint h → ℝ} (hs : ∀ z : RPoint h, Primitive z → F z ≤ G z) :
    avg F ≤ avg G := div_le_div_of_nonneg_right
    (sum_le_sum fun z hz => hs z (mem_filter.mp hz).2) (mass_pos _).le

lemma avg_add (F G : RPoint h → ℝ) :
    avg (fun z => F z + G z) = avg F + avg G := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_mul (c : ℝ) (F : RPoint h → ℝ) :
    avg (fun z => c * F z) = c * avg F := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma avg_sum {ι : Type*} (I : Finset ι) (F : ι → RPoint h → ℝ) :
    avg (fun z => ∑ i ∈ I, F i z) = ∑ i ∈ I, avg (F i) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

lemma avg_abs (F : RPoint h → ℝ) : |avg F| ≤ avg (fun z => |F z|) := by
  rw [avg,avg,abs_div,abs_of_pos (mass_pos h)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (mass_pos _).le

def aligned (S : Finset ZPoint) (hj : j ∣ h) (z : RPoint h) : Finset ZPoint :=
  S.filter fun u => crossP (red j u) (shrink hj z) = 0

omit [NeZero h] in
lemma aligned_det {S : Finset ZPoint} (hp : ∀ u ∈ S, prim u)
    (hj : j ∣ h) {z : RPoint h} (hz : Primitive z) :
    ∀ v ∈ aligned S hj z, ∀ w ∈ aligned S hj z, (j:ℤ) ∣ det v w := by
  intro v hv w hw
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨hw,hb⟩ := mem_filter.mp hw
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← red_cross]
  rw [crossP_swap,neg_eq_zero] at hb
  obtain ⟨b,hb'⟩ := ((hz.reduce hj).crossP_zero_iff ((hp w hw).red_primitive j)).mp hb
  rw [← hb',crossP_scaleP_right,ha,mul_zero]

lemma mean_re (F : RPoint h → ℂ) (u : ZPoint) (hj : j ∣ h) :
    (meanArc F u j).re = avg (fun z =>
      if crossP (red j u) (shrink hj z) = 0 then psi j * (F z).re else 0) := by
  rw [meanArc_arc hj,avg_re]
  congr 1
  ext z
  unfold arc
  split <;> simp [mul_comm]

lemma weighted_cs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℂ) :
    |(x*conj y).re| ≤ a/b * ‖x‖^2 + b/a * ‖y‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  field_simp
  nlinarith [sq_nonneg (a*‖x‖-b*‖y‖),mul_nonneg
    (mul_nonneg ha.le hb.le) (mul_nonneg (norm_nonneg x) (norm_nonneg y))]

end
end WangSieve.Band

end SourceProjBandAvg

/- ProjBandSplit -/
section SourceProjBandSplit

namespace WangSieve.Band
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

variable {h j g a : ℕ} [NeZero h]

def meanNorm (S : Finset ZPoint) (hj : j ∣ h) (X : RPoint h → ZPoint → ℂ) : ℝ :=
  psi j * avg (fun z => ∑ u ∈ aligned S hj z, ‖X z u‖^2)

lemma split (S : Finset ZPoint) (hj : j ∣ h) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (X Y : RPoint h → ZPoint → ℂ) :
    (∑ u ∈ S, |(meanArc (fun z => X z u * conj (Y z u)) u j).re|) ≤
      r/s * meanNorm S hj X + s/r * meanNorm S hj Y := by
  calc
    _ ≤ ∑ u ∈ S, avg (fun z : RPoint h =>
        if crossP (red j u) (shrink hj z) = 0 then
          psi j * (r/s * ‖X z u‖^2 + s/r * ‖Y z u‖^2) else 0) := by
      refine sum_le_sum fun u _ => ?_
      rw [mean_re _ _ hj]
      refine (avg_abs _).trans (avg_mono fun z _ => ?_)
      split
      · rw [abs_mul,abs_of_nonneg (psi_nonneg _)]
        exact mul_le_mul_of_nonneg_left (weighted_cs hr hs _ _) (psi_nonneg _)
      · simp
    _ = _ := by
      rw [← avg_sum]
      unfold meanNorm
      simp only [← avg_mul,← avg_add]
      congr 1
      ext z
      simp only [aligned,sum_filter,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split <;> ring

def sliceSum (F : Family) (l : ℕ) (J : Finset ℕ) {h : ℕ} (z : RPoint h) (u : ZPoint) : ℂ :=
  ∑ x ∈ J, sliced F z (l*x) (red _ u)

lemma rectangle (F : Family) (g a : ℕ) (X Y : Finset ℕ) (u : ZPoint) :
    (∑ x ∈ X, ∑ y ∈ Y, (sharedMean F g a x y u).re) =
      (meanArc (q := sharedPart g a) (fun z =>
        sliceSum F (sharedLevel g a) X z u * conj (sliceSum F (sharedLevel g a) Y z u))
          u (sharedLine g a)).re := by
  simp only [sharedMean,meanArc,sliceSum,map_sum,sum_mul,mul_sum,pavg_sum,Complex.re_sum]
  exact sum_comm

end
end WangSieve.Band

end SourceProjBandSplit

/- ProjBandSlice -/
section SourceProjBandSlice

namespace WangSieve.Band
open Finset RPoint DualMath
open scoped Classical ComplexConjugate
noncomputable section

variable {g a k e : ℕ} {T : ℝ} {I J : Finset ℕ} {F : Family}

def packed (g a : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.image (fun x => sharedLevel g a * x)

lemma line_dvd (hg : 0 < g) (ha : a ∣ g) : sharedLine g a ∣ sharedPart g a :=
  Nat.div_dvd_of_dvd (good_sharedPart hg ha).2.2.1

lemma packed_mem (hg : 0 < g) (ha : a ∣ g) (hJ : J ⊆ innerSet T I g a k e)
    {m : ℕ} (hm : m ∈ packed g a J) :
    0 < m ∧ sharedPart g a * m ∈ I ∧ (sharedPart g a).Coprime m ∧
      (sharedLevel g a * e) ∣ m := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hgx,hax,_,he,_⟩ := mem_filter.mp (hJ hx)
  rw [← mul_assoc,sharedLevel_eq hg ha]
  exact ⟨Nat.mul_pos (sharedLevel_pos hg ha) (mem_Icc.mp hx).1,hgx,
    sharedCoprime hg ha hax,Nat.mul_dvd_mul_left _ he⟩

lemma packed_new (hg : 0 < g) (ha : a ∣ g) (hJ : J ⊆ innerSet T I g a k e)
    (hf : NewOn I F) (z : RPoint (sharedPart g a)) :
    NewOn (packed g a J) (sliced F z) := by
  intro m hm _
  obtain ⟨_,hm,hc,_⟩ := packed_mem hg ha hJ hm
  exact slice_new hc _ (hf _ hm) z

lemma packed_sum (hg : 0 < g) (ha : a ∣ g) (J : Finset ℕ)
    (z : RPoint (sharedPart g a)) (u : ZPoint) :
    acts (packed g a J) (sliced F z) u = sliceSum F (sharedLevel g a) J z u := by
  unfold acts packed
  rw [sum_image (show Set.InjOn (fun x => sharedLevel g a*x) J from
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (sharedLevel_pos hg ha) he)]
  rfl

lemma packed_energy (hg : 0 < g) (ha : a ∣ g) (hJ : J ⊆ innerSet T I g a k e)
    (hf : NewOn I F) :
    avg (fun z : RPoint (sharedPart g a) =>
      ∑ m ∈ packed g a J, rowEnergy m (sliced F z m)) ≤ baseMass T I F g a k e := by
  rw [avg_sum]
  calc
    _ = ∑ m ∈ packed g a J, rowEnergy (sharedPart g a*m) (F (sharedPart g a*m)) := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hp,hm,hc,_⟩ := packed_mem hg ha hJ hm
      have : NeZero m := ⟨hp.ne'⟩
      have he := congrArg Complex.re (slice_energy hc _ (hf _ hm))
      simp only [avg_re,Complex.ofReal_re] at he
      simp only [rowEnergy_eq,sliced]
      exact he
    _ ≤ _ := by
      unfold packed baseMass
      rw [sum_image (show Set.InjOn (fun x => sharedLevel g a*x) J from
        fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (sharedLevel_pos hg ha) he)]
      refine le_trans (b := ∑ x ∈ J, rowEnergy (g*x) (F (g*x))) ?_
        (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => rowEnergy_nonneg _ _))
      refine le_of_eq (sum_congr rfl fun x _ => ?_)
      exact congrArg (fun n => rowEnergy n (F n)) (show sharedPart g a *
        (sharedLevel g a*x) = g*x by rw [← mul_assoc,sharedLevel_eq hg ha])

lemma packed_indices (hg : 0 < g) (ha : a ∣ g) (hJ : J ⊆ innerSet T I g a k e)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    {m : ℕ} (hm : m ∈ packed g a J) :
    0 < m ∧ (m:ℝ) ≤ 2*T/(sharedPart g a:ℝ) ∧ sharedLevel g a * e ∣ m := by
  obtain ⟨hp,hm,_,hd⟩ := packed_mem hg ha hJ hm
  refine ⟨hp,?_,hd⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),mul_comm,← Nat.cast_mul]
  exact (hi _ hm).2

end
end WangSieve.Band

end SourceProjBandSlice

/- ProjBandLocal -/
section SourceProjBandLocal

namespace WangSieve.Band
open Finset RPoint DualMath Origin
open scoped Classical
noncomputable section

variable {g a k e : ℕ} {β δ C D T A V : ℝ} {I J : Finset ℕ} {S : Finset ZPoint} {F : Family}

def localRate (β δ C T A V : ℝ) (g a e : ℕ) : ℝ :=
  let j := sharedLine g a
  let d := sharedLevel g a * e
  let Q := 2*T / ((g:ℝ)*e)
  let N := max ((j:ℝ)*d) (8*V^2/A) / ((j:ℝ)*d)
  psi d * (C * (Q*N)^δ * (Q^2 + N^β))

lemma localRate_nonneg (h : Frame β δ C D T A) (V : ℝ) (g a e : ℕ) :
    0 ≤ localRate β δ C T A V g a e := by
  have ht := h.pt
  have hc := h.pc
  have hp : 0 < A := by linarith [h.pa]
  have hd := psi_nonneg (sharedLevel g a*e)
  unfold localRate
  dsimp only
  positivity

lemma entry_nonneg (h : Frame β δ C D T A) (V : ℝ) (g a e : ℕ) :
    0 ≤ bandEntry β δ C T A V g a e :=
  mul_nonneg (psi_nonneg _) (localRate_nonneg h V g a e)

lemma local_delta (h : Frame β δ C D T A) (hg : 0 < g) (ha : a ∣ g) (he : 0 < e)
    (hn : (g:ℝ)*e ≤ 2*T) :
    DeltaDiv (sharedLevel g a * e) (2*T/(sharedPart g a:ℝ))
      (max ((sharedLine g a:ℝ)*(sharedLevel g a * e:ℕ)) (8*V^2/A) / (sharedLine g a:ℝ))
      (localRate β δ C T A V g a e) := by
  have hj := sharedLine_pos hg ha
  have hd := Nat.mul_pos (sharedLevel_pos hg ha) he
  have hq : (sharedPart g a:ℝ) * (sharedLevel g a * e:ℕ) = (g:ℝ)*e := by
    rw [← Nat.cast_mul,← mul_assoc,sharedLevel_eq hg ha,Nat.cast_mul]
  apply Delta.divisor hd
  rw [div_div,hq,div_div]
  exact h.firstExp _ _ ((one_le_div (by positivity)).mpr hn)
    ((one_le_div (by positivity)).mpr (le_max_left _ _))

lemma local_mass (h : Frame β δ C D T A) (hg : 0 < g) (ha : a ∣ g) (he : 0 < e)
    (hn : (g:ℝ)*e ≤ 2*T) (hJ : J ⊆ innerSet T I g a k e)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hS : Shape (8*V^2/A) S) (z : RPoint (sharedPart g a)) (hz : Primitive z) :
    (∑ u ∈ aligned S (line_dvd hg ha) z, ‖sliceSum F (sharedLevel g a) J z u‖^2) ≤
      localRate β δ C T A V g a e * ∑ m ∈ packed g a J, rowEnergy m (sliced F z m) := by
  have hs := hS.subset (show aligned S (line_dvd hg ha) z ⊆ S from filter_subset _ _)
  have hp (m : ℕ) (hm : m ∈ packed g a J) := packed_indices hg ha hJ hi hm
  have hc (m : ℕ) (hm : m ∈ packed g a J) : m.Coprime (sharedLine g a) :=
    (packed_mem hg ha hJ hm).2.2.1.symm.of_dvd_right (line_dvd hg ha)
  have hd := (local_delta (V := V) h hg ha he hn).with_direction (sharedLine_pos hg ha)
    (hs.mono (le_max_right _ _)) (aligned_det hS.primitive _ hz) hp hc
  have hh := hd.dual (localRate_nonneg h V g a e) (fun m hm => (hp m hm).1)
    hs.primitive _ (packed_new hg ha hJ hf z)
  simp only [packed_sum hg ha] at hh
  exact hh

lemma mean_norm_bound (h : Frame β δ C D T A) (hg : 0 < g) (ha : a ∣ g) (he : 0 < e)
    (hn : (g:ℝ)*e ≤ 2*T) (hJ : J ⊆ innerSet T I g a k e)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) (hf : NewOn I F)
    (hS : Shape (8*V^2/A) S) :
    meanNorm S (line_dvd hg ha) (sliceSum F (sharedLevel g a) J) ≤
      bandEntry β δ C T A V g a e * baseMass T I F g a k e := by
  change psi (sharedLine g a) * _ ≤
    psi (sharedLine g a) * localRate β δ C T A V g a e * baseMass T I F g a k e
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (psi_nonneg _)
  refine le_trans (avg_mono (local_mass h hg ha he hn hJ hi hf hS)) ?_
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (packed_energy hg ha hJ hf) (localRate_nonneg h V g a e)

end
end WangSieve.Band

end SourceProjBandLocal
