import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WindowMesh
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceRational
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ProductTests

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

private theorem atom_mesh_budget {D L : ℝ} (hd : 1 ≤ D)
    (hl : 2*(10*10^10 + 8*sliceCap + 10) ≤ L) :
    L*(6*10^10+D)+6*sliceCap + ((D+1)*(L*10^10)+D*sliceCap) ≤ D*L^2/2 := by
  have hc : 0 ≤ sliceCap := by unfold sliceCap; positivity
  have hl₁ : 1 ≤ L := by linarith only [hc,hl]
  have h₁ : L ≤ L*D := le_mul_of_one_le_right (by linarith) hd
  have h₂ : D ≤ L*D := le_mul_of_one_le_left (by linarith) hl₁
  have h₃ : 1 ≤ L*D := hl₁.trans h₁
  linarith only [mul_le_mul_of_nonneg_right hl (zero_le_one.trans h₃), h₁, h₃,
    mul_le_mul_of_nonneg_right h₃ hc, mul_le_mul_of_nonneg_right h₂ hc,
    mul_nonneg (zero_le_one.trans h₃) hc]

theorem atom_intervals (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (t : ℝ), |t| ≤ (N : ℝ)^2 →
      ∃ S ⊆ Icc (N/5) (4*N/5), (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
        ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1100*H N →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
        ∀ (χ : DirichletCharacter ℂ q) (a b c : ℕ), a+b+c ∈ Icc 1 10 →
          ‖atomError hN χ a b c t l u‖ ≤ (H N : ℝ) / Real.log N ^ A := by
  filter_upwards [eventually_ge_atTop 60,mesh_size (A+2),window_mesh (A+2),
    grid_many (A+2) (max B (A+2+3)), (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*(10*10^10+8*sliceCap+10)))] with N hn hsize hw hm hbig
  intro hN t ht
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨hn',hlog,hH,hL,_⟩ := hsize
  have hlog₁ : 1 ≤ Real.log N := by linarith
  have hp : 0 < Real.log N := zero_lt_one.trans_le hlog₁
  obtain ⟨W,hW,hw₁,hw₂⟩ := hw
  obtain ⟨S,hS,hcard,hgood⟩ := hm t ht W
    (hW.trans (pow_le_pow_right₀ hlog₁ (le_max_right ..))) hw₁
  refine ⟨S,hS,hcard.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (pow_le_pow_right₀ hlog₁ (by omega))),?_⟩
  intro x hx hx' l u hxl hlu hux q _ hq χ a b c hj
  obtain ⟨z,hz,hz'⟩ := hgood x hx hx'
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  have hh : 26400 * H N ≤ N := by exact_mod_cast hH
  have hx₃ : (N:ℝ)/6 ≤ x := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ x*6 by omega)
  have hx₄ : 2 ≤ (x:ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
  have hn₁ : 1 < (N:ℝ) := by linarith
  have hk : (∑ i : Slots a b c, bucket (gridδ N) (atomUpper N i)) < gridK N := by
    apply total_buckets hn'
    · rw [slice_slot_card]
      exact (mem_Icc.mp hj).2
    · intro i
      exact (sliceEnd_gt_one hn₁ ((sliceBands_wide a b c i).1.trans
        (sliceBands_wide a b c i).2.1)).le
    · intro i
      rw [atomUpper,sliceEnd,← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hn₁.le
      have hi : (sliceWide i:ℝ) ≤ 2000 := by exact_mod_cast (sliceBands_wide a b c i).2.2
      push_cast
      linarith
  let D := (H N:ℝ) / Real.log N ^ (A+2)
  have hd : 1 ≤ D := (one_le_div (by positivity)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL))
  have pre (y : ℕ) (hxy : x ≤ y) (hy : y ≤ u) :
      ‖atomError hN χ a b c t x y‖ ≤ ((H N:ℝ) / Real.log N ^ A) / 2 := by
    have hyN : (y:ℝ)+2 ≤ N := by exact_mod_cast (show y+2 ≤ N by omega)
    obtain ⟨w,hw',hv,hr⟩ := hw₂ x y hx₃ (Nat.cast_le.mpr hxy) (by linarith)
      (by exact_mod_cast (show y ≤ x+1100*H N by omega))
    have hs := (hw₁ w hw').2.1
    have hg : ‖testDiff N t a b c w χ z‖ < D :=
      hz' w hw' q (hq.trans (pow_le_pow_right₀ hlog₁ (le_max_left ..))) χ a b c hj
    let v := x * Real.exp (gridδ N * w)
    have hxv : (x:ℝ) ≤ v := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg (gridδ_pos hn').le (Nat.cast_nonneg _)))
    have hvN : v + 2 ≤ N := (add_le_add_left hv _).trans hyN
    have hmain : ‖atomError hN χ a b c t x v‖ ≤
        Real.log N * (6*10^10 + ‖testDiff N t a b c w χ z‖) + 6*sliceCap :=
      atomWindow_bound hN χ hj hn₁ (gridδ_pos hn') (gridδ_tiny hn') hx₄ hvN hs
        (startCells_nowrap hn' (by omega) hs hz).le
        (mem_startCells.mp hz).1 (mem_startCells.mp hz).2 hk t
    have hvy : (y:ℝ)-v ≤ D := sub_le_iff_le_add'.mpr hr
    have hb := atomError_bound hN χ hj (hx₄.trans hxv) hv (by linarith) t
    rw [atomError_add hN χ (mem_Icc.mp hj).2 (by linarith) hxv hv t,
      show (H N:ℝ)/Real.log N ^ A = D * Real.log N ^ 2 by
        unfold D; rw [pow_add]; field_simp]
    refine (norm_add_le ..).trans ((add_le_add hmain hb).trans
      (le_trans ?_ (atom_mesh_budget hd hbig)))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg.le)
      hp.le) le_rfl) (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add hvy le_rfl) (by positivity))
      (mul_le_mul_of_nonneg_right hvy (by unfold sliceCap; positivity)))
  have h := pre u (hxl.trans hlu) le_rfl
  have h' := pre l hxl hlu
  rw [atomError_add hN χ (mem_Icc.mp hj).2 (by linarith) (Nat.cast_le.mpr hxl)
    (Nat.cast_le.mpr hlu) t] at h
  have hh' := (norm_sub_le _ _).trans (add_le_add h h')
  rwa [add_sub_cancel_left,add_halves] at hh'

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

theorem slice_window_quadratic {N : ℕ} (hn : 1 ≤ N)
    (h : 8000*sliceLip*1100^2 ≤ Real.log N) :
    (8000 * sliceLip / ((N:ℝ) * Real.log N)) * (1100*(H N:ℝ))^2 ≤ 1 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hc := sliceLip_pos
  have hp : 0 < Real.log N := lt_of_lt_of_le (by positivity) h
  have hh : (H N:ℝ)^2 ≤ N := by
    have hf : (H N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h'
    exact h'.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm (N:ℝ)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul h hh (by positivity) hp.le)

private theorem slice_window_model {a b c N q : ℕ} {x l u : ℝ}
    (χ : DirichletCharacter ℂ q) (hj : a+b+c ≤ 10)
    (hn : 1 ≤ N) (hg : 4 * Real.log 8 ≤ Real.log N)
    (h : 8000*sliceLip*1100^2 ≤ Real.log N)
    (hx : (N:ℝ)/8 ≤ x) (hl : x ≤ l) (hu : u ≤ 2*N)
    (hlu : l ≤ u) (hux : u ≤ x+1100*H N) (t : ℝ) :
    ‖atomModel χ N a b c t l u -
      (if χ = 1 ∧ t = 0 then ((u-l:ℝ):ℂ) * (sliceNorm a b c N x:ℂ) else 0)‖ ≤
      (4 * sliceCap) * N / |t| + 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) (hx.trans hl)
  have hc := sliceLip_pos
  have hg' := slice_log_pos hg
  have hq := slice_window_quadratic hn h
  have h₀ : 0 ≤ (4 * sliceCap) * N / |t| := by unfold sliceCap; positivity
  by_cases hχ : χ = 1
  · simp only [atomModel,hχ,ite_true,true_and]
    by_cases ht : t = 0
    · subst t
      have hi : (∫ n in Set.Ioc l u, phase 0 n) = ((u-l : ℝ) : ℂ) := by
        simp only [phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
          setIntegral_const, Real.volume_real_Ioc_of_le hlu, Complex.real_smul, mul_one]
      rw [ite_eq_left rfl,← hi]
      apply le_trans _ (le_add_of_nonneg_left h₀)
      rw [pow_two,← mul_assoc] at hq
      refine le_trans ?_ (((mul_le_mul_of_nonneg_left (show u-l ≤ 1100*H N by linarith)
        (show 0 ≤ 8000 * sliceLip / ((N:ℝ)*Real.log N) * (1100 * H N) by
          positivity))).trans hq)
      refine slice_phase_const hj _ _ hl' hlu _ _ fun n hn' => ?_
      refine (sliceNorm_lipschitz hj hp hg
        ⟨(hx.trans hl).trans hn'.1.le,hn'.2.trans hu⟩ ⟨hx,hl.trans (hlu.trans hu)⟩).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans hn'.1.le))]
      exact mul_le_mul_of_nonneg_left (by linarith [hn'.2]) (by positivity)
    · rw [ite_eq_right ht,sub_zero]
      refine (slice_phase_decay hj hp hg (hx.trans hl) hu hlu ht).trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hlu)
        (by linarith : u-l ≤ 1100*H N) 2) (by positivity)).trans hq
  · simp only [atomModel,hχ,false_and,ite_false,sub_zero,norm_zero]
    positivity

private theorem slice_window_budget {N H L t : ℝ} (A : ℕ)
    (hn : 0 < N) (hH : 0 < H) (hl : 3 ≤ L) (hd : 1 ≤ H/L^(A+1)) (hc : 4*sliceCap ≤ L)
    (ht : t = 0 ∨ N/H * L^(A+2) ≤ |t|) :
    H/L^(A+1) + (4*sliceCap*N/|t| + 1) ≤ H/L^A := by
  have hp : 0 < L := by linarith
  have h₁ : 4*sliceCap*N/|t| ≤ H/L^(A+1) := by
    rcases ht with rfl | ht
    · rw [abs_zero,div_zero]
      positivity
    have hx : 0 < |t| := lt_of_lt_of_le (by positivity) ht
    rw [div_le_div_iff₀ hx (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hH.le)
    calc
      _ ≤ L*N*L^(A+1) := by gcongr
      _ = _ := by rw [show A+2 = A+1+1 from rfl,pow_succ _ (A+1)]; field_simp
  rw [show H/L^A = H/L^(A+1)*L by rw [pow_succ]; field_simp]
  linarith only [h₁,hd,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hd)]


theorem atom_phase (A B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (t : ℝ), |t| ≤ (N : ℝ)^2 →
      (t = 0 ∨ (N:ℝ)/H N * Real.log N^(A+2) ≤ |t|) →
      ∃ S ⊆ Icc (N/5) (4*N/5), (S.card : ℝ) ≤ (N : ℝ) / Real.log N ^ A ∧
        ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S →
        ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1100*H N →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
        ∀ (χ : DirichletCharacter ℂ q) (a b c : ℕ), a+b+c ∈ Icc 1 10 →
        ‖atomRange hN χ a b c t (Ioc l u) -
          (if χ = 1 ∧ t = 0 then ((u-l:ℕ):ℂ) * (sliceNorm a b c N x:ℂ) else 0)‖ ≤
          (H N : ℝ) / Real.log N ^ A := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [atom_intervals (A+1) B, mesh_size (A+1),eventually_ge_atTop 60,
    hlog.eventually (eventually_ge_atTop (4*Real.log 8)),
    hlog.eventually (eventually_ge_atTop (8000*sliceLip*1100^2)),
    hlog.eventually (eventually_ge_atTop (4*sliceCap))] with N ha hsize hn hg h hcap
  intro hN t ht ht'
  obtain ⟨hn',hl,hh,hL,_⟩ := hsize
  have hp : 0 < Real.log N := by linarith
  have hH : 1 ≤ (H N:ℝ) / Real.log N ^ (A+1) := (one_le_div (by positivity)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL))
  have hH' : 0 < (H N:ℝ) := lt_of_lt_of_le (by positivity : 0 < Real.log N^(A+1))
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hL))
  obtain ⟨S,hS,hcard,hgood⟩ := ha hN t ht
  refine ⟨S,hS,hcard.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))),?_⟩
  intro x hx hx' l u hxl hlu hux q _ hq χ a b c hj
  have he := hgood x hx hx' l u hxl hlu hux q hq χ a b c hj
  rw [atomError,Nat.floor_natCast,Nat.floor_natCast] at he
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
  have hh' : 26400 * H N ≤ N := by exact_mod_cast hh
  have hx₃ : (N:ℝ)/8 ≤ x := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ x*8 by omega)
  have hm := slice_window_model χ (mem_Icc.mp hj).2 hN hg h hx₃ (Nat.cast_le.mpr hxl)
    (by exact_mod_cast (show u ≤ 2*N by omega)) (Nat.cast_le.mpr hlu)
    (by exact_mod_cast hux) t
  rw [← Nat.cast_sub hlu,Complex.ofReal_natCast] at hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he hm).trans
    (slice_window_budget A (by linarith) hH' (by linarith) hH hcap ht'))

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

theorem log_le_specV (B : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ,
    (q:ℝ) ≤ Real.log N ^ B → q ≤ specV N := by
  have hs := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ) < 99/1000)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs] with N hh q hq
  apply Nat.le_floor
  change (q:ℝ) ≤ (N:ℝ)^(99/1000:ℝ)
  exact hq.trans (by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) B),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (99/1000:ℝ)),one_mul] using hh)

theorem slice_rough_unit {n q N : ℕ} (hn : 0 < n) (hq : 0 < q) (hQ : q ≤ specV N)
    (hr : ∀ p ∈ n.primeFactors, specV N < p) : n.Coprime q := by
  refine Nat.coprime_of_dvd fun p hp hn' hq' => ?_
  exact (hr p (Nat.mem_primeFactors.mpr ⟨hp,hn',hn.ne'⟩)).not_ge
    ((Nat.le_of_dvd hq hq').trans hQ)

theorem slice_atom_units {x X N : ℕ} {Q : ℝ} (hN : 1 ≤ N)
    (h : ∀ q : ℕ, (q:ℝ) ≤ Q → q ≤ specV N) (a b c : ℕ) :
    SliceUnits x X Q (fun n => primeAtom N hN n a b c) := by
  intro n hn q hq hQ hbad
  have h₁ : 0 < n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
  have he : (actualBands N hN).tuples a b c n = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hp =>
      hbad (slice_rough_unit h₁ hq (h q hQ) (Bands.is_rough hp))
  simp [primeAtom,he]

theorem slice_signed_units {x X N : ℕ} {Q : ℝ}
    (h : ∀ q : ℕ, (q:ℝ) ≤ Q → q ≤ specV N) :
    SliceUnits x X Q (specSigned N) := by
  intro n hn q hq hQ hbad
  have h₁ : 0 < n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
  exact ite_eq_right fun hr => hbad (slice_rough_unit h₁ hq (h q hQ) hr)

def windowTypical (P : ℕ → ℕ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, (S.card:ℝ) ≤ δ * N ∧
    ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S → P N x

theorem windowTypical.frame {P : ℕ → ℕ → Prop} (h : windowTypical P) (j : Bool) :
    ∀ᶠ d in specAlmost, ∃ x ∈ Icc (d.N/5) (4*d.N/5),
      (∀ y, specIndex d j y ∈ Ioc x (x+1100*H d.N)) ∧ P d.N x := by
  intro δ hδ
  filter_upwards [h δ hδ,mesh_size 1,eventually_ge_atTop 60] with N ht hs hn _
  obtain ⟨S,hS,hgood⟩ := ht
  let f (x : ℕ) := if j then N - x - 1050*H N else x+1
  refine ⟨S.image f,(Nat.cast_le.mpr card_image_le).trans hS,?_⟩
  intro d hd hb he
  subst N
  have hh : 26400 * H d.N ≤ d.N := by exact_mod_cast hs.2.2.1
  have hm := d.ready.2.2.1
  have hm' : 0 < d.M := NeZero.pos _
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp hb
  let x := if j then d.N - d.t - 1050*H d.N else d.t-1
  have hx : x ∈ Icc (d.N/5) (4*d.N/5) := by
    rw [mem_Icc]
    unfold x
    split <;> omega
  have hf : f x = d.t := by unfold f x; split <;> omega
  refine ⟨x,hx,?_,hgood x hx fun h => he (mem_image.mpr ⟨x,h,hf⟩)⟩
  intro y
  have hy := y.val_lt
  rw [specIndex,mem_Ioc]
  unfold x
  split <;> omega

end BilateralAnchor.Cost

open Filter Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

theorem slice_log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

noncomputable def atomFn (a b c N n : ℕ) :=
  if hN : 1 ≤ N then primeAtom N hN n a b c else 0

theorem atom_typical {a b c : ℕ} (hj : a+b+c ∈ Icc 1 10)
    (ε : ℝ) (hε : 0 < ε) (q : ℕ) :
    windowTypical fun N x =>
      SliceCharacters x (x+1100*H N) q (ε*H N) (atomFn a b c N) (sliceLambda a b c) ∧
      SliceUnits x (x+1100*H N) q (atomFn a b c N) := by
  intro δ hδ
  let C := sliceLip*(1000*Real.log 8)
  filter_upwards [atom_phase 1 1,log_le_specV 1,eventually_ge_atTop 60,
    slice_log_grows.eventually_ge_atTop (q:ℝ),slice_log_grows.eventually_ge_atTop (1/δ),
    slice_log_grows.eventually_ge_atTop ((1+1100*C)/ε),
    slice_log_grows.eventually_ge_atTop (4*Real.log 8)] with N ha hv hn hq hd hl hg
  have hN : 1 ≤ N := by omega
  have hp := slice_log_pos hg
  have hc : 0 ≤ C := by
    have := sliceLip_pos
    have := Real.log_pos (show (1:ℝ) < 8 by norm_num)
    unfold C
    positivity
  obtain ⟨S,_,hS,hgood⟩ := ha hN 0 (by simp) (Or.inl rfl)
  rw [pow_one] at hS
  rw [div_le_iff₀ hδ] at hd
  rw [div_le_iff₀ hε] at hl
  refine ⟨S,hS.trans ?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)]
  intro x hx hx'
  have he : atomFn a b c N = fun n => primeAtom N hN n a b c := by
    funext n
    simp only [atomFn,dite_eq_left hN]
  rw [he]
  have hQ (p : ℕ) (hh : (p:ℝ) ≤ q) : (p:ℝ) ≤ Real.log N ^ 1 := by
    rw [pow_one]
    exact hh.trans hq
  refine ⟨?_,slice_atom_units hN (fun p h => hv p (hQ p h)) a b c⟩
  intro l u hx₁ hx₂ hx₃ p hp' hq' χ
  let _ : NeZero p := ⟨hp'.ne'⟩
  have he' := hgood x hx hx' l u hx₁ hx₂ hx₃ p (hQ p hq') χ a b c hj
  simp only [atomRange,twist,phase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    and_true,pow_one] at he'
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hxx : (x:ℝ) ∈ Set.Icc ((N:ℝ)/8) (2*N) := by
    obtain ⟨hx₄,hx₅⟩ := mem_Icc.mp hx
    constructor
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show N ≤ x*8 by omega)
    · exact_mod_cast (show x ≤ 2*N by omega)
  have hm := sliceNorm_bound (mem_Icc.mp hj).2 hn' hg hxx
  have hb : (H N:ℝ)/Real.log N + (1100*H N)*(C/Real.log N) ≤ ε*H N := by
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (H N))]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he' ?_).trans hb)
  split
  · rw [← mul_sub,norm_mul,Complex.norm_natCast,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (by exact_mod_cast (show u-l ≤ 1100*H N by omega)) hm
      (abs_nonneg _) (by positivity)
  · rw [sub_self,norm_zero]
    positivity

theorem atom_frames {a b c : ℕ} (hj : a+b+c ∈ Icc 1 10)
    (j : Bool) (ε : ℝ) (hε : 0 < ε) (q : ℕ) (_hq : 0 < q) :
    ∀ᶠ d in specAlmost, ∃ x ∈ Icc (d.N/5) (4*d.N/5),
      (∀ y, specIndex d j y ∈ Ioc x (x+1100*H d.N)) ∧
      SliceCharacters x (x+1100*H d.N) q (ε*H d.N) (atomFn a b c d.N) (sliceLambda a b c) ∧
      SliceUnits x (x+1100*H d.N) q (atomFn a b c d.N) :=
  (atom_typical hj ε hε q).frame j

end BilateralAnchor.Cost
