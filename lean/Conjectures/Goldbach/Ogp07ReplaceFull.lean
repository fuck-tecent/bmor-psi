import Mathlib
import Conjectures.Goldbach.Ogp02OneModel
import Conjectures.Goldbach.Ogp07ReplaceDistinct.MrtMain
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Pretentious
import Conjectures.Goldbach.Ogp07CancellationFull.VPSingle

noncomputable section
open Finset OGPWindow
open scoped Classical
open Conjectures.Goldbach.Ogp07.L4

namespace Conjectures.Goldbach.Ogp07.Peluse.Varied
open SingleApprox

def Residual (X : ℕ) (K : ℝ) (h : ℕ → ℂ) : Prop :=
  ∃ r : ℕ → ℂ, h = (fun n => r n / 2) ∧ SingleApprox.Pair h ∧ AP X r K

set_option maxHeartbeats 900000 in
lemma canonical :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ A : ℕ, 16 ≤ A ∧ ∀ (X : ℕ), A ≤ X →
      ∀ f g : ℕ → ℂ, B f → f 1 = 1 → calModel X f g →
      ∃ a : ℕ → ℂ, (∀ n, 0 < n → ‖a n‖ ≤ 1) ∧
        (∀ n, 1 ≤ n → n ≤ X → a n = g n) ∧
        Residual X K (fun n => (f n - a n) / 2) := by
  obtain ⟨P,hP,hperiod⟩ := SingleApprox.periodic
  obtain ⟨D,_,hdist⟩ := nonsmall_calDistRough_t_le
    Conjectures.Goldbach.Ogp07.Mrt.halasz_mean_value_proved
  let K := max 2 errorK
  have hk : 2 ≤ K := le_max_left _ _
  refine ⟨2*K, by linarith, max P D, by omega, ?_⟩
  intro X hX f g hf h1 hg
  have hx : 16 ≤ X := by omega
  unfold calModel at hg
  split_ifs at hg with hs
  · refine ⟨fun _ => 0, by simp, fun n hn hn' => (hg n hn hn').symm,
      (fun n => f n - 0), rfl, ⟨f,f,0,hf,hf,by simp,fun _ => by simp⟩,?_⟩
    intro u d k hu hd hk' hend
    simp only [sub_zero]
    exact (hs u d k hu hd hk' hend).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 2*K))
      (by linarith [(y_bounds hx).1]))
  obtain ⟨q,χ,s,t,hq,hqy,hsy,hmin,ht,hmax,heq⟩ := hg
  have hrough := hdist X (by omega) f q χ s t hf h1 hs hq hqy hsy hmin ht hmax
  let b := calB X f q χ t
  let m := calModelMult X f q χ t
  let a := fun n => b * m n
  have hb : ‖b‖ ≤ 1 := norm_calB_le_one (by omega) hf χ t
  have hm : B m := isBoundedMult_calModelMult X hf q χ t
  have ha : ∀ n, 0 < n → ‖a n‖ ≤ 1 := by
    intro n hn
    unfold a
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hm.1 n hn)
  have hag : ∀ n, 1 ≤ n → n ≤ X → a n = g n :=
    fun _ hn hn' => (calModel_eq_b_mul_mult heq hn hn').symm
  refine ⟨a,ha,hag,(fun n => f n - a n),rfl,⟨f,m,b,hf,hm,hb,fun _ => rfl⟩,?_⟩
  apply ap_of_periodic hx hk (le_max_right _ _)
  · intro n hn
    exact (norm_sub_le _ _).trans (by linarith [hf.1 n hn, ha n hn])
  intro M r hM hl hr hry v
  refine hperiod (by omega) hM hl hf h1 (fun n h _ => ha n h) hq hqy ht hrough
    ?_ hr hry (mask v r) (mask_one _ _) (mask_period _ _)
  intro i j hi hj hij his
  rw [hag _ (Nat.mul_pos hi (mem_Icc.mp (mem_filter.mp hj).1).1) hij]
  exact heq i j hi hj hij his

lemma res_decay {K : ℝ} (hk : 1 ≤ K) (R : ℕ) (hR : 1 ≤ R) (s : ℕ) (hs : 2 ≤ s) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (M X : ℕ) (h : ℕ → ℂ), 16 ≤ M → M ≤ X →
      X ≤ R*M → Residual X K h →
      U s M h ≤ C * Real.exp (-c * Real.log (Real.log M)) := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨c,hc,hd⟩ := SingleApprox.decay (one_le_mul_of_one_le_of_one_le hk hR') s
  refine ⟨Real.exp 1,c,Real.exp_pos _,hc,?_⟩
  rintro M X h hM hm hx ⟨r,rfl,hp,ha⟩
  have hap : AP M r (K*R) := by
    intro u d k hu hdk hk' he
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hy : 0 < calY M := by linarith [(y_bounds hM).1]
    refine (ha u d k hu hdk hk' (he.trans hm)).trans ?_
    rw [mul_assoc K]
    refine (div_le_div_of_nonneg_left (by positivity) hy ?_).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) (by linarith : 0 ≤ K)) hy.le)
    unfold calY
    exact Real.rpow_le_rpow hlog (Real.log_le_log (by positivity) (by exact_mod_cast hm)) (by norm_num)
  have hh := hd M r hM hs hp hap
  rw [SingleApprox.scale_U] at hh
  linarith

-- Adapted from Ogp07CancellationFull.VPFlat, VPCombine and VPSingle.
lemma pair_box_upper {s M H : ℕ} (hm : 1 ≤ M) (f : ℕ → ℂ) (hf : SingleApprox.Pair f)
    (μ : Fin s → DirWeight) (hw : ∀ i z, (μ i).w z ≤ 1 / (H:ℝ)) :
    boxPowR μ (cut M f) ^ 2 ≤
      (1/(H:ℝ))^s * (U (s+1) M f * (M * (3*(M:ℝ))^(s+1))) := by
  let D := Fintype.piFinset (fun i => (μ i).fejer.supp)
  let T := D ∪ Fintype.piFinset (fun _ : Fin s => Icc (-(M:ℤ)) (M:ℤ))
  refine (box_flat μ (cut M f) hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (sum_le_sum_of_subset_of_nonneg (show D ⊆ T from subset_union_left)
    (fun d _ _ => sq_nonneg _)).trans
  rw [squares_total M s f T subset_union_right]
  have hc : (0:ℝ) < (cubes (s+1) M).card :=
    by exact_mod_cast card_pos.mpr (cubes_nonempty _ hm)
  have hn : 0 ≤ U (s+1) M f := by unfold U; positivity
  have hp := pow_le_of_le_one hn (SingleApprox.U_le_one hm hf) (by positivity : (2^(s+1):ℕ) ≠ 0)
  rw [U_pow] at hp
  exact ((div_le_iff₀ hc).mp hp).trans (mul_le_mul_of_nonneg_left (card_upper _ _ hm) hn)

set_option maxHeartbeats 800000 in
lemma combine_res {J : ℝ} (hJ : 1 ≤ J) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (P : Fin (k+1) → Polynomial ℤ) (hp : P 0 = 0) (hinj : Function.Injective P)
    (he : ∀ i, (P i).eval 0 = 0) (hdeg : ∀ i, (P i).natDegree ≤ d)
    (htop : (P (Fin.last k)).natDegree = d)
    (hdiff : ∀ i, i ≠ Fin.last k → (P (Fin.last k) - P i).natDegree = d)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧
      ∀ (X Y : ℕ) (M : Fin (k+1) → ℕ) (f : Fin (k+1) → ℕ → ℂ) (w : ℤ → ℂ) (ρ : ℝ),
      Y₀ ≤ Y → Y^d ≤ X → X ≤ R*Y^d → (∀ i, M i ≤ X) →
      16 ≤ M (Fin.last k) → X ≤ R*M (Fin.last k) →
      Residual X J (f (Fin.last k)) →
      (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
      0 < ρ → ρ ≤ 1 →
      ρ * ((X:ℝ)*Y) ≤ ‖∑ y ∈ Icc (1:ℤ) Y, w y *
        ∑ x ∈ Icc (1:ℤ) X, ∏ i, cut (M i) (f i) (x + (P i).eval y)‖ →
      ρ ≤ D * Real.exp (-δ * Real.log (Real.log (M (Fin.last k)))) := by
  subst d
  obtain ⟨top,hdesc⟩ := varied_descends hk P hp hinj he hdeg hdiff
  obtain ⟨s,q,a,b,t,Y₀,hs,_,ha,hb,ht,hY₀,hpet⟩ :=
    peluse_cor38_phase_box k P 0 hk hp he hdeg hd hk top hdesc
  obtain ⟨C,c,hC,hc,hu⟩ := res_decay hJ R hR (s+1) (by omega)
  let d := (P (Fin.last k)).natDegree
  let v := a / (R:ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hb' : 0 < b := by linarith
  refine ⟨Real.exp (max (t / (2*d) * (2*(1 + Real.log R)))
    ((Real.log C + c*(4*R) + (↑(s+1:ℕ):ℝ)*Real.log 3 - (↑(s+2:ℕ):ℝ)*Real.log v) /
    ((↑(s+2:ℕ):ℝ)*b))), min (t/(2*d)) (c/((↑(s+2:ℕ):ℝ)*b)),Real.exp_pos _,?_,Y₀,hY₀,?_⟩
  · unfold d; positivity
  intro X Y M f w ρ hY hy hx hm hM hX hf hw hw' hr hr1 hcorr
  have hxm : 16 ≤ X := hM.trans (hm _)
  have hpy : 1 ≤ Y := hY₀.trans hY
  have hsup (i) (x : ℤ) (hu : x ∉ Icc (1:ℤ) X) : cut (M i) (f i) x = 0 := by
    have hi := hm i
    rw [mem_Icc] at hu
    rw [cut,ite_eq_right (by omega)]
  have hnorm (i) (x : ℤ) : ‖cut (M i) (f i) x‖ ≤ 1 := by
    rw [cut]
    split
    · next h => exact hw _ _ (by omega)
    · simp
  have hcase := hpet Y hY X hy w hw' (fun i => cut (M i) (f i)) ρ hr hr1 hnorm
    (hsup 0) (by
      intro i x hu
      apply hsup
      rw [mem_Icc] at hu ⊢
      have h : ∀ A : ℕ, X ≤ (A+1)*X := fun _ => Nat.le_mul_of_pos_left _ (by omega)
      intro hmem
      apply hu
      constructor
      · omega
      · exact hmem.2.trans (by exact_mod_cast h _)) hcorr
  have hml : 1 ≤ Real.log (M (Fin.last k)) := log_one (by exact_mod_cast hM)
  have hle := Real.log_le_log (show (0:ℝ) < M (Fin.last k) by positivity)
    (show (M (Fin.last k):ℝ) ≤ X by exact_mod_cast hm _)
  refine exp_cost (X := (X:ℝ)) (s := s) (d := d) (Y := (Y:ℝ)) (R := (R:ℝ)) (n := Real.log (Real.log (M (Fin.last k))))
    hr (by positivity) (by positivity) (by positivity) hd hv hb' ht hC hc
    (Real.log_nonneg hml)
    (by linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (M (Fin.last k)) by linarith)])
    (by exact_mod_cast hx) (le_add_of_nonneg_right (by positivity)) ?_
  rcases hcase with hsmall|⟨H,hH,hl,_,μ,hμ,hbox⟩
  · exact Or.inl hsmall
  right
  have hl' : v * ρ^b * (X:ℝ) ≤ H := by
    refine le_trans ?_ hl
    have hXR : (X:ℝ) / R ≤ ((Y^d:ℕ):ℝ) := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast hx
    calc
      _ = a * ρ^b * ((X:ℝ)/R) := by unfold v; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXR (by positivity)
  have hv' : v ≤ a := div_le_self ha.le (by exact_mod_cast hR)
  have hlo : v * ρ^b * (X:ℝ) ≤ boxPowR μ (cut (M (Fin.last k)) (f (Fin.last k))) :=
    le_trans (by gcongr) hbox
  have hupp := pair_box_upper (by omega : 1 ≤ M (Fin.last k)) _ (Exists.choose_spec hf).2.1 μ hμ
  have hmain := norm_cancel s (by positivity) (by positivity)
    (show (M (Fin.last k):ℝ) ≤ X by exact_mod_cast hm _) (by positivity)
    (U_nonneg _ _ _) (by positivity) hl' hlo hupp
  exact hmain.trans (mul_le_mul_of_nonneg_right (hu _ _ _ hM (hm _) hX hf) (by positivity))

variable {k : ℕ}

def ResEstimate (J : ℝ) (P : Family k) (j : Fin (k+1)) (C c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = degreeMax P) →
    Residual (scaleK P (degreeMax P) * N) J (f j) → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    let Y := rootY (degreeMax P) N
    ‖amount P N Y f w‖ ≤ ((N:ℝ)*Y)*C*Real.exp (-c*Real.log (Real.log N))

lemma single_res {J : ℝ} (hJ : 1 ≤ J) (hk : 1 ≤ k) (P : Family k) (hp : P 0 = 0)
    (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0) (j : Fin (k+1)) :
    ∃ (C c : ℝ) (A : ℕ), 0 < C ∧ 0 < c ∧ 16 ≤ A ∧ ResEstimate J P j C c A := by
  by_cases hj : ∀ i, i ≠ j → (P j - P i).natDegree = degreeMax P
  case neg =>
    refine ⟨1,1,16,one_pos,one_pos,le_rfl,?_⟩
    intro N hN f w hd
    exact (hj hd).elim
  let d := degreeMax P
  let K := scaleK P d
  let R := K*2^d
  let σ := Equiv.swap (Fin.last k) j
  let Q := shifted P σ
  have hσ : σ (Fin.last k) = j := Equiv.swap_apply_left _ _
  have hd : 1 ≤ d := distinguished hk hp hi he
  have hK : 1 ≤ K := by unfold K scaleK; omega
  have hKR : K ≤ R := Nat.le_mul_of_pos_right K (by positivity)
  have hq : Q 0 = 0 := sub_self _
  have hqi : Function.Injective Q := fun _ _ h => σ.injective (hi (sub_left_inj.mp h))
  have hqe : ∀ i, (Q i).eval 0 = 0 := by simp [Q,shifted,he]
  have hqd : ∀ i, (Q i).natDegree ≤ d := by
    intro i
    exact Polynomial.natDegree_sub_le _ _ |>.trans
      (max_le (le_sup (f := fun i => (P i).natDegree) (mem_univ (σ i)))
        (le_sup (f := fun i => (P i).natDegree) (mem_univ (σ 0))))
  have hdiff : ∀ i, i ≠ Fin.last k → (Q (Fin.last k) - Q i).natDegree = d := by
    intro i hn
    have hne : σ i ≠ j := hσ ▸ σ.injective.ne hn
    unfold Q shifted
    rw [sub_sub_sub_cancel_right,hσ]
    exact hj _ hne
  have ht : (Q (Fin.last k)).natDegree = d := by
    have hn : (0:Fin (k+1)) ≠ Fin.last k := by
      intro h
      have := congrArg Fin.val h
      simp [Fin.last] at this
      omega
    simpa only [hq,sub_zero] using hdiff 0 hn
  obtain ⟨C,c,hC,hc,A,hA,hbound⟩ := combine_res hJ hk hd Q hq hqi hqe hqd ht hdiff R (hK.trans hKR)
  refine ⟨(K:ℝ)*C,c,max 16 (A^d),by positivity,hc,le_max_left _ _,?_⟩
  intro N hn f w _ hf hfn hw Y
  let X := K*N
  have hN : 16 ≤ N := (le_max_left _ _).trans hn
  have hroot := root_spec hd hA ((le_max_right _ _).trans hn)
  have hY : A ≤ Y := hroot.1
  have hYp := hA.trans hY
  have hnx : N ≤ X := Nat.le_mul_of_pos_left N hK
  have hXp : 16 ≤ X := hN.trans hnx
  have hx : X ≤ R*Y^d := by
    change K*N ≤ K*2^d*Y^d
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hroot.2.2
  let M := fun i => lengthAt N X (σ i)
  have hm (i) : M i ≤ X := by unfold M lengthAt; split <;> omega
  have hm' (i) : N ≤ M i := by unfold M lengthAt; split <;> omega
  have hmx : X ≤ R * M (Fin.last k) := Nat.mul_le_mul hKR (hm' _)
  let S := ‖amount P N Y f w‖
  by_cases h0 : S = 0
  · change S ≤ _
    rw [h0]; positivity
  have hs : 0 < S := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let ρ := S / ((X:ℝ)*Y)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < (X:ℝ)*Y)).mpr
    exact (amount_norm hfn hw).trans (by gcongr)
  have heq : ρ*((X:ℝ)*Y) = S := div_mul_cancel₀ _ (by positivity)
  have hh := hbound X Y M (fun i => f (σ i)) (fun y => w y.toNat) ρ hY
    (hroot.2.1.trans hnx) hx hm (hN.trans (hm' _)) hmx
    (by simpa only [hσ] using hf)
    (fun i => hfn (σ i)) (fun y => hw _) hρ hρ1 (by
      rw [heq]
      exact le_of_eq (congrArg norm (amounts_eq hp rfl hroot.2.1 σ f w)))
  have hlog : 1 ≤ Real.log N := log_one (by exact_mod_cast hN)
  have hll := Real.log_le_log (show 0 < Real.log N by linarith)
    (Real.log_le_log (by positivity) (show (N:ℝ) ≤ M (Fin.last k) by exact_mod_cast hm' _))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hll (neg_nonpos.mpr hc.le))) hC.le)
  change S ≤ _
  rw [← heq]
  apply (mul_le_mul_of_nonneg_right hh' (show (0:ℝ) ≤ (X:ℝ)*Y by positivity)).trans
  apply le_of_eq
  have heX : (X:ℝ) = (K:ℝ)*N := Nat.cast_mul K N
  rw [heX]
  ring

-- Adapted from Ogp07ReplaceDistinct.L4Model. Telescope with the globally bounded representatives of the prescribed models.
set_option maxHeartbeats 900000 in
lemma telescope {P : Family k} {N Y X : ℕ} {J T : ℝ} (hT : 0 ≤ T)
    (f g : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ)
    (hf_bdd : ∀ i n, 0 < n → ‖f i n‖ ≤ 1)
    (hg_bdd : ∀ i n, 0 < n → ‖g i n‖ ≤ 1)
    (hfg_spec : ∀ j, g j = f j ∨ ((∀ i, i ≠ j → (P j-P i).natDegree = degreeMax P) ∧
       Residual X J (fun n => (f j n - g j n) / 2)))
    (hb : ∀ j (h : Fin (k+1) → ℕ → ℂ),
      (∀ i, i ≠ j → (P j-P i).natDegree = degreeMax P) → Residual X J (h j) →
      (∀ i n, 0 < n → ‖h i n‖ ≤ 1) → ‖amount P N Y h w‖ ≤ T) :
    ‖∑ z ∈ area P N Y, w z.2 * ((∏ i, f i (arg P z i).toNat) - (∏ i, g i (arg P z i).toNat))‖ ≤
      (↑(k+1:ℕ):ℝ) * (2*T) := by
  have htel : ∑ z ∈ area P N Y,
      w z.2 * ((∏ i, f i (arg P z i).toNat) - (∏ i, g i (arg P z i).toNat)) =
      ∑ j : Fin (k + 1), ∑ z ∈ area P N Y,
        w z.2 *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat) *
           (f j (arg P z j).toNat - g j (arg P z j).toNat) *
           (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat)) := by
    calc ∑ z ∈ area P N Y,
          w z.2 * ((∏ i, f i (arg P z i).toNat) - (∏ i, g i (arg P z i).toNat))
        = ∑ z ∈ area P N Y, ∑ j : Fin (k + 1),
            w z.2 *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat) *
               (f j (arg P z j).toNat - g j (arg P z j).toNat) *
               (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [fin_prod_sub_prod_eq, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  -- Bound each j-slice individually using the residual estimate on (1/2) • (f j - g j)
  have hslice : ∀ j : Fin (k + 1),
      ‖∑ z ∈ area P N Y,
        w z.2 *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat) *
           (f j (arg P z j).toNat - g j (arg P z j).toNat) *
           (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat))‖ ≤
        2*T := by
    intro j
    rcases hfg_spec j with hEq | ⟨hdegj, hres⟩
    · have hzero : ∀ z ∈ area P N Y,
          w z.2 *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat) *
             (f j (arg P z j).toNat - g j (arg P z j).toNat) *
             (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat)) = 0 := by
        intro z _; rw [hEq, sub_self, mul_zero, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero hzero, norm_zero]
      positivity
    · let h : Fin (k + 1) → ℕ → ℂ := fun i n =>
        if i < j then g i n else if i = j then (f j n - g j n) / 2 else f i n
      have hh_bdd : ∀ i n, 0 < n → ‖h i n‖ ≤ 1 := by
        intro i n hn1
        dsimp only [h]
        split_ifs with hlt heq
        · exact hg_bdd i n hn1
        · rw [norm_div, Complex.norm_ofNat]
          have hsub : ‖f j n - g j n‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hf_bdd j n hn1, hg_bdd j n hn1])
          linarith
        · exact hf_bdd i n hn1
      have hprod_eq : ∀ z ∈ area P N Y,
          w z.2 *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat) *
             (f j (arg P z j).toNat - g j (arg P z j).toNat) *
             (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat)) =
          (2 : ℂ) * (w z.2 * ∏ i : Fin (k + 1), h i (arg P z i).toNat) := by
        intro z _
        let a : Fin (k + 1) → ℂ := fun i => h i (arg P z i).toNat
        have hpart : (Finset.univ : Finset (Fin (k + 1))) =
            insert j ((Finset.univ.filter (fun i : Fin (k + 1) => i < j)) ∪
              (Finset.univ.filter (fun i : Fin (k + 1) => j < i))) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl heq
          · exact Or.inr (Or.inr hgt)
        have hj_not : j ∉ (Finset.univ.filter (fun i : Fin (k + 1) => i < j)) ∪
            (Finset.univ.filter (fun i : Fin (k + 1) => j < i)) := by
          simp
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (k + 1) => i < j))
            (Finset.univ.filter (fun i : Fin (k + 1) => j < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact lt_asymm (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
        have hprod : ∏ i : Fin (k + 1), a i =
            a j * (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), a i) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), a i) := by
          conv_lhs => rw [hpart]
          rw [Finset.prod_insert hj_not, Finset.prod_union hdisj, mul_assoc]
        have hlt_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), a i =
            ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j), g i (arg P z i).toNat := by
          refine Finset.prod_congr rfl fun i hi => ?_
          dsimp only [a, h]; simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        have hgt_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), a i =
            ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j < i), f i (arg P z i).toNat := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hji := (Finset.mem_filter.mp hi).2
          dsimp only [a, h]
          simp only [not_lt.mpr hji.le, hji.ne', ↓reduceIte]
        have hj_eq : a j = (f j (arg P z j).toNat - g j (arg P z j).toNat) / 2 := by
          dsimp only [a, h]; simp only [lt_irrefl j, ↓reduceIte]
        change w z.2 * _ = (2 : ℂ) * (w z.2 * ∏ i : Fin (k + 1), a i)
        rw [hprod, hlt_eq, hgt_eq, hj_eq]
        ring
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum, norm_mul,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have he : h j = fun n => (f j n - g j n) / 2 := by funext n; simp [h]
      exact mul_le_mul_of_nonneg_left (hb j h hdegj (he.symm ▸ hres) hh_bdd) (by norm_num)
  rw [htel]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => hslice j)).trans
  simp [nsmul_eq_mul]

end Conjectures.Goldbach.Ogp07.Peluse.Varied
end

open Conjectures.Goldbach.Ogp07.Peluse.Varied
open Conjectures.Goldbach.Ogp07.L4

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Ogp07ReplaceFull : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let cal := fun (X : ℕ) (f g : ℕ → ℂ) =>
     let Y := Real.log X ^ (1/1000000 : ℝ)
     let small := ∀ u d k : ℕ, 0 < u → 0 < d → 0 < k → u+(k-1)*d ≤ X → ‖∑ i ∈ Finset.range k, f (u+i*d)‖ ≤ X/Y
     let D := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) =>
       ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, (1-(f p*star (χ p)*Complex.exp (-Complex.I*t*Real.log p)).re)/p
     let R := fun n : ℕ => ∀ p ∈ n.primeFactors, 4*Y < (p : ℝ)
     let S := (Finset.Icc 1 X).filter R
     if small then (∀ n : ℕ, 1 ≤ n → n ≤ X → g n = 0) else
     ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ), 0 < q ∧ (q : ℝ) ≤ 2*Y ∧ |s| ≤ Y^10 ∧
     (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (v : ℝ), 0 < r → (r : ℝ) ≤ 2*Y → |v| ≤ Y^10 → D q χ s ≤ D r ψ v) ∧
     let A := fun v : ℝ => ‖∑' n : ℕ, if 0 < n ∧ R n then
       (∏ p ∈ n.primeFactors, (f p * star (χ p))^(n.factorization p)) *
        Complex.exp ((-1-1/(Real.log X : ℂ)-Complex.I*v)*Real.log n) else 0‖
     |t| ≤ Real.log X ∧ (∀ v : ℝ, |v| ≤ Real.log X → A v ≤ A t ∧ (A v = A t → t ≤ v)) ∧
     let b := (∑ a ∈ S, f a*star (χ a)*Complex.exp (-Complex.I*t*Real.log a))/S.card
     ∀ d a : ℕ, 0 < d → a ∈ S → d*a ≤ X → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ 4*Y) →
     g (d*a) = f d*b*χ a*Complex.exp (Complex.I*t*Real.log a)
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    ∃ E : ℝ, 1 ≤ E ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (f g : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    (∀ j, g j = f j ∨ ((∀ i, i ≠ j → (P j-P i).natDegree = D) ∧ B (f j) ∧ f j 1 = 1 ∧ cal X (f j) (g j))) →
    ‖∑ z ∈ V, w z.2 * ((∏ i, f i (v z i).toNat) - (∏ i, g i (v z i).toNat))‖ ≤ S.card * C * Real.exp (-c*L^(1/E))) := by
  classical
  intro B0 cal k P hk hp hi he d _ _
  obtain ⟨J,hJ,A₀,hA₀,hcal⟩ := canonical
  choose C c A hC hc _ hbound using single_res hJ hk P hp hi he
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hCi := hC i
  refine ⟨1,le_rfl,(↑(k+1:ℕ):ℝ)*2*C i,c j,by positivity,hc j,max A₀ (Finset.univ.sup A),?_⟩
  intro N hN S v V L X f g w hf hw hspec
  have hn : 16 ≤ N := by omega
  have hnx : N ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hx : A₀ ≤ X := by omega
  have hL : 0 ≤ L := Real.log_nonneg (OGPWindow.log_one (by exact_mod_cast hn))
  let Y := rootY (degreeMax P) N
  have hs : S.card = N*Y := by
    unfold S
    rw [Finset.card_product,Nat.card_Icc,Nat.card_Icc]
    simp [Y,rootY,degreeMax,d]
  have hrep : ∀ a, ∃ b : ℕ → ℂ, (∀ n, 0 < n → ‖b n‖ ≤ 1) ∧
      (∀ n, 1 ≤ n → n ≤ X → b n = g a n) ∧
      (b = f a ∨ ((∀ l, l ≠ a → (P a-P l).natDegree = degreeMax P) ∧
        Residual X J (fun n => (f a n - b n) / 2))) := by
    intro a
    rcases hspec a with heq | ⟨hd,hB,h1,hm⟩
    · exact ⟨f a,hf a,fun n _ _ => congrFun heq.symm n,Or.inl rfl⟩
    have hm' : Conjectures.Goldbach.Ogp07.L4.calModel X (f a) (g a) := by
      dsimp only [cal] at hm
      unfold calModel
      split_ifs at hm with hsm_raw
      · have hsm : calSmall X (f a) := hsm_raw
        simp only [hsm, ↓reduceIte]
        exact hm
      · have hsm : ¬ calSmall X (f a) := hsm_raw
        simp only [hsm, ↓reduceIte]
        rcases hm with ⟨q, χ, s, t, hq0, hqY, hsY, hmin, htlog, hmax, hg_eq⟩
        refine ⟨q, χ, s, t, hq0, hqY, hsY, ?_, htlog, ?_, ?_⟩
        · intro r ψ v hr0 hrY hvY
          have hle := hmin r ψ v hr0 hrY hvY
          have hcongr : ∀ (q' : ℕ) (χ' : DirichletCharacter ℂ q') (v' : ℝ)
              (inst : DecidablePred Nat.Prime),
              (∑ p ∈ @Finset.filter ℕ Nat.Prime inst (Finset.Icc 2 X),
                (1 - (f a p * star (χ' p) * Complex.exp (-Complex.I * v' * Real.log p)).re) / (p : ℝ)) =
              calDist X (f a) q' χ' v' := fun q' χ' v' inst => by
            unfold calDist
            exact Finset.sum_congr (by ext p; simp [Finset.mem_filter]) fun _ _ => rfl
          rw [hcongr q χ s _, hcongr r ψ v _] at hle
          exact hle
        · intro v hv
          have hAv : ∀ v' : ℝ, ∀ (inst : DecidablePred (fun n : ℕ => 0 < n ∧ ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))),
              ‖∑' n : ℕ, @ite ℂ (0 < n ∧ ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ)) (inst n)
                ((∏ p ∈ n.primeFactors, (f a p * star (χ p)) ^ (n.factorization p)) *
                  Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v') * Real.log (n : ℝ))) 0‖ =
              calA X (f a) q χ v' := fun v' inst => by
            unfold calA calRough calY
            congr 1; congr 1; ext n; split_ifs <;> rfl
          have hmv := hmax v hv
          rw [hAv v _, hAv t _] at hmv
          exact hmv
        · intro d a hd ha hda hds
          have hS_eq : ∀ (inst : DecidablePred (fun n : ℕ => ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))),
              @Finset.filter ℕ (fun n : ℕ => ∀ p ∈ n.primeFactors, 4 * Real.log (X : ℝ) ^ (1 / 1000000 : ℝ) < (p : ℝ))
                inst (Finset.Icc 1 X) = calS X := fun inst => by
            ext x; simp [calS, calRough, calY, Finset.mem_filter]
          have hge := hg_eq d a hd (by rw [hS_eq]; exact ha) hda hds
          rw [hS_eq] at hge
          exact hge
    obtain ⟨b,hb,hbg,hr⟩ := hcal X hx _ _ hB h1 hm'
    exact ⟨b,hb,hbg,Or.inr ⟨hd,hr⟩⟩
  choose b hb hbg hr using hrep
  let T := (N:ℝ)*Y*C i*Real.exp (-c j*L)
  have ht : 0 ≤ T := by unfold T; positivity
  have htel := telescope (P := P) (N := N) (Y := Y) ht f b w hf hb hr (by
    intro a h hd hh hnorm
    have hNA : A a ≤ N := (Finset.le_sup (f := A) (Finset.mem_univ a)).trans
      ((le_max_right _ _).trans hN)
    apply (hbound a N hNA h w hd hh hnorm hw).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hmax a (Finset.mem_univ _)) (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hmin a (Finset.mem_univ _))) hL))
      (Real.exp_pos _).le (mul_nonneg (by positivity) hCi.le))
  have hy : Y ^ degreeMax P ≤ N :=
    (root_spec (distinguished hk hp hi he) (le_refl 1) (by simp; omega)).2.1
  rw [hs,Nat.cast_mul,div_one,Real.rpow_one]
  refine le_trans (le_of_eq ?_) (htel.trans (le_of_eq ?_))
  · apply congrArg norm
    refine Finset.sum_congr ?_ fun z hz => ?_
    · ext z
      simp [V,S,v,area,arg,Y,rootY,degreeMax,d]
    have hz' : z ∈ area P N Y := by
      simpa [V,S,v,area,arg,Y,rootY,degreeMax,d] using hz
    have heq : ∏ a, g a (v z a).toNat = ∏ a, b a (arg P z a).toNat := by
      refine Finset.prod_congr rfl fun a _ => ?_
      have hpos := (Finset.mem_filter.mp hz').2 a
      have hup := upper_arg hp rfl hy hz' a
      change arg P z a ≤ (lengthAt N X a : ℤ) at hup
      change g a (arg P z a).toNat = _
      apply (hbg a _ (by omega) ?_).symm
      unfold lengthAt at hup
      split at hup <;> omega
    rw [heq]
    rfl
  · unfold T
    ring
