import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsSingle
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime078

/-!
Adapted from Prime073, Prime077 and Prime078 of Pascadi2025TriplyWellFactorable5over8,
Goldbach-Proofs contributors, yiffyi, Apache-2.0,
2c186563df257c6465cdc194c067fee8eccb94c5.

Only the bilinear cells require the flexible Type II estimate.
The long cells and the removal of prime powers use the pointwise weight bound.
-/

open private Pascal.Prime.cell_log_budget from Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime078
open private Pascal.Prime.shell_log_budget from Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime078

namespace Pascal.Prime
open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (tau)
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
private theorem eventually_flex_bilinear_cells {L : ℕ} (hGRH : Goldbach.GRH) (hII : FlexTypeII L)
    (a A W : ℕ) (ha : 1 ≤ a) (hW : 1 ≤ W) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), H/2 ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)),
      meshInterior H W l u k →
      (H:ℝ)^(6/100:ℝ) ≤ (hbLength b s:ℝ) →
      (hbLength b s:ℝ) ≤ (H:ℝ)^(374/1000:ℝ) →
      (∃ i ∈ s, (H:ℝ)^(1/100:ℝ) ≤ ((2^(b i).val:ℕ):ℝ)) →
      ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → Flexible η L H Q lam →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  obtain ⟨K,U,G,J,hII⟩ := hII a η A 1 ha hη hη'
  have hSW := eventually_groupSW hGRH (η := 1/200) (by norm_num) U (G+1) J (by omega)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hII,hSW,eventually_groupRough K,eventually_meshWidth W hW,
    eventually_scale_room,hlog.eventually_ge_atTop 12, eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)).eventually_ge_atTop 2),
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).eventually_ge_atTop 128)]
    with H hII hSW hrough hw hroom h12 hH hηbig hbig
  intro l u hlu hu j hj hj' b k s hk hslo hshi hi Q lam hQ hl
  rcases hi with ⟨i,hi,hib⟩
  set T := Nat.nthRoot 3 H
  set P := primeRoughProduct H
  let F := meshGroup (T := T) (P := P) b k s
  let B := meshGroup (T := T) (P := P) b k sᶜ
  have hbox : hbMeshBox (T := T) (P := P) W b k = B*F := by
    rw [meshBox_split b k s,mul_comm]
  rw [hbox]
  by_cases hz : ∀ n ∈ Ioc l u, (B*F) n = 0
  · have hzero (q : ℕ) : centeredOn a q (Ioc l u) (B*F) = 0 :=
      sum_eq_zero fun n hn => by rw [hz _ hn,zero_mul]
    simp [hzero]
    positivity
  push Not at hz
  obtain ⟨n, hn, hne⟩ := hz
  obtain ⟨m₀,n₀,hmn,hm₀,hn₀⟩ := pair_nonzero hne
  have hcard : Fintype.card (Slot j) ≤ 6 := by rw [slot_card hj]; omega
  have hs₆ (t : Finset (Slot j)) : t.card ≤ 6 := (card_le_univ _).trans hcard
  have hmw (t : Finset (Slot j)) : meshWidth H W t.card ≤ 3/2 :=
    (meshWidth_mono H W (hs₆ t)).trans hw
  have hP := meshLength_of_nonzero hH b k s (hmw s) hn₀
  have hB := meshLength_of_nonzero hH b k sᶜ (hmw _) hm₀
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  have hNlo : (H:ℝ)^(6/100:ℝ) ≤ (3/2)*meshLength k s := hslo.trans hP.1
  have hMlo : (H:ℝ)^(625/1000:ℝ) ≤ (3/2)*meshLength k sᶜ := by
    have hnH : n ∈ Ioc (H/2) H :=
      mem_Ioc.mpr ⟨hlu.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hu⟩
    have htot : n ≤ 2^(2*j) * hbLength b univ := by
      have he := Nat.mul_le_mul (meshGroup_support hH b k sᶜ hm₀).2.2.2
        (meshGroup_support hH b k s hn₀).2.2.2
      rw [hmn] at he
      refine he.trans_eq ?_
      rw [mul_mul_mul_comm,← pow_add,
        show hbLength b sᶜ * hbLength b s = hbLength b univ by rw [mul_comm,hb_length_split]]
      congr 2
      simp [add_comm,slot_card hj]
    have h1 : (H:ℝ) ≤ 128*(hbLength b univ:ℝ) := by
      have hn' : H ≤ 2*n := by have := (mem_Ioc.mp hnH).1; omega
      have h64 : (2:ℕ)^(2*j) ≤ 64 := by
        exact (Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 6)).trans (by decide)
      exact_mod_cast hn'.trans ((Nat.mul_le_mul_left 2
        (htot.trans (Nat.mul_le_mul_right _ h64))).trans_eq (by ring))
    have h2 : (H:ℝ)^(999/1000:ℝ) ≤ hbLength b univ := by
      rw [show (999/1000:ℝ)=1-1/1000 by norm_num,Real.rpow_sub hH₀,Real.rpow_one,
        div_le_iff₀ (by positivity)]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) (hbLength b univ))])
    have h3 : (H:ℝ)^(625/1000:ℝ) * (H:ℝ)^(374/1000:ℝ) ≤
        (hbLength b sᶜ:ℝ)*(H:ℝ)^(374/1000:ℝ) := by
      rw [← Real.rpow_add hH₀, show (625/1000+374/1000:ℝ)=999/1000 by norm_num]
      refine h2.trans ?_
      rw [← hb_length_split b s, Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hshi (by positivity)
    exact (le_of_mul_le_mul_right h3 (by positivity)).trans hB.1
  let N := meshScale (meshLength k s)
  let M := meshScale (meshLength k sᶜ)
  have hN4 : 4 ≤ meshLength k s := by linarith [hroom.1]
  have hM4 : 4 ≤ meshLength k sᶜ := by linarith [hroom.2.1]
  have hNs := meshScale_le_add_one (meshLength k s)
  have hMs := meshScale_le_add_one (meshLength k sᶜ)
  have hnlo : (H:ℝ)^(59/1000:ℝ) ≤ N := by
    dsimp [N]
    have hp : 1 ≤ (H:ℝ)^(59/1000:ℝ) := Real.one_le_rpow hH₁ (by norm_num)
    linarith [hroom.2.2.1]
  have hnup : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) := by
    have h64 : (2:ℝ)^s.card ≤ 64 :=
      (pow_le_pow_right₀ (by norm_num) (hs₆ s)).trans (by norm_num)
    exact (meshScale_lt (by linarith)).le.trans (hP.2.trans
      ((mul_le_mul h64 hshi (by positivity) (by norm_num)).trans hroom.2.2.2.1))
  have hM1 : 2 ≤ M := by exact_mod_cast (show (2:ℝ) ≤ M by dsimp [M]; linarith)
  have hN1 : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by dsimp [N]; linarith)
  have hplus : (M:ℝ)*N ≤ H := by
    have h := mul_le_mul (meshScale_lt (by linarith : 1 ≤ meshLength k sᶜ)).le
      (meshScale_lt (by linarith : 1 ≤ meshLength k s)).le (Nat.cast_nonneg _)
      (meshLength_pos k _).le
    rw [mul_comm (meshLength k sᶜ),mesh_length_split] at h
    refine h.trans ?_
    exact (le_mul_of_one_le_left (meshLength_pos k univ).le (meshWidth_ge H W _)).trans (hk.2.trans (by exact_mod_cast hu))
  have hminus : (H:ℝ) / Real.log H ≤ (M:ℝ)*N := by
    have hfull := (meshGroup_support hH b k univ
      (show meshGroup (T := T) (P := P) b k univ n ≠ 0 by
        change hbMeshBox (T := T) (P := P) W b k n ≠ 0; simpa [hbox] using hne)).2.1
    have hn' : (H:ℝ) ≤ 2*n := by
      have := (mem_Ioc.mp hn).1
      exact_mod_cast (show H ≤ 2*n by omega)
    have hfull' := hfull.trans (mul_le_mul_of_nonneg_right (hmw univ) (meshLength_pos k univ).le)
    have hhalf : meshLength k sᶜ ≤ 2*M ∧ meshLength k s ≤ 2*N := by
      dsimp [M,N]
      constructor <;> linarith
    have hp := mul_le_mul hhalf.2 hhalf.1 (meshLength_pos k _).le (by positivity : 0 ≤ 2*(N:ℝ))
    rw [mesh_length_split] at hp
    have h : (H:ℝ) ≤ 12*(M:ℝ)*N := by nlinarith
    apply (div_le_iff₀ (by linarith : 0 < Real.log H)).mpr
    change 12 ≤ Real.log H at h12
    have he := mul_le_mul_of_nonneg_left h12 (show 0 ≤ (M:ℝ)*N by positivity)
    exact h.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  have hMN : M*N ≤ H := by exact_mod_cast hplus
  have hMh : 2*M ≤ H := (by simpa only [mul_comm 2 M] using Nat.mul_le_mul_left M hN1 : 2*M ≤ M*N).trans hMN
  have hNh : 2*N ≤ H := (Nat.mul_le_mul_right N hM1).trans hMN
  have hMF : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M) := fun _ hm =>
    meshGroup_dyadic hH b k sᶜ hM4 (hmw _) hm
  have hNF : ∀ n, F n ≠ 0 → n ∈ Ioc N (2*N) := fun _ hn =>
    meshGroup_dyadic hH b k s hN4 (hmw _) hn
  have hinside (m n : ℕ) (hm : B m ≠ 0) (hn : F n ≠ 0) : m*n ∈ Ioc l u := by

    have hm' := meshGroup_support hH b k sᶜ hm
    have hn' := meshGroup_support hH b k s hn
    have hmin : meshLength k univ ≤ (m:ℝ)*n := by
      rw [← mesh_length_split k s,mul_comm]
      exact mul_le_mul hm'.1 hn'.1 (meshLength_pos k _).le (Nat.cast_nonneg _)
    have htop : (m:ℝ)*n ≤ meshWidth H W (Fintype.card (Slot j))*meshLength k univ := by
      have hmesh := (meshWidth_ge H W sᶜ.card).trans' zero_le_one
      have hx := mul_le_mul hm'.2.1 hn'.2.1 (Nat.cast_nonneg _)
        (mul_nonneg hmesh (meshLength_pos k sᶜ).le)
      refine hx.trans_eq ?_
      rw [mul_mul_mul_comm,
        show meshLength k sᶜ * meshLength k s = meshLength k univ by rw [mul_comm,mesh_length_split]]
      congr 1
      unfold meshWidth
      rw [← pow_add]
      congr 1
      simp [add_comm]
    exact mem_Ioc.mpr ⟨by exact_mod_cast hk.1.trans_le hmin,by exact_mod_cast htop.trans hk.2⟩
  simp_rw [centered_rectangle hMF hNF hinside]
  have hxi : (H:ℝ)^(1/200:ℝ) ≤ ((2^(b i).val-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow),Nat.cast_one]
    have he : (H:ℝ)^(1/100:ℝ) = ((H:ℝ)^(1/200:ℝ))^2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
    rw [he] at hib
    nlinarith [sq_nonneg ((H:ℝ)^(1/200:ℝ)-2)]
  have hcap : 64*hbLength b s ≤ H := by
    have hpow : (H:ℝ)^(374/1000:ℝ)*(H:ℝ)^(1/1000:ℝ) ≤ (H:ℝ) := by
      rw [← Real.rpow_add hH₀]
      exact Real.rpow_le_self_of_one_le hH₁ (by norm_num)
    change 128 ≤ (H:ℝ)^(1/1000:ℝ) at hbig
    have hc : (64:ℝ) ≤ (H:ℝ)^(1/1000:ℝ) := by linarith
    have he := (mul_le_mul hc hshi (Nat.cast_nonneg _) (Real.rpow_nonneg hH₀.le _)).trans
      ((mul_comm ..).le.trans hpow)
    exact_mod_cast he
  have hic : 2*2^(b i).val ≤ H := by
    have he : hbLength b (s.erase i)*2^(b i).val = hbLength b s := prod_erase_mul _ _ hi
    have hp := Finset.prod_pos (s := s.erase i) (fun z _ => Nat.two_pow_pos (b z).val)
    change 0 < hbLength b (s.erase i) at hp
    have hbi : 2^(b i).val ≤ hbLength b s := (Nat.le_mul_of_pos_left _ hp).trans_eq he
    exact ((Nat.mul_le_mul_left 2 hbi).trans (Nat.mul_le_mul_right _ (by decide))).trans hcap
  have hflo : (hbLength b s:ℝ) ≤ 2*N := by
    dsimp [N]
    linarith
  have hsw' := hSW T j W b k s i N hi (hs₆ _) hxi hic hcap hflo
  have hsw : SW H N U G J F := by
    intro q _ χ hχ hq d X Y hd hdH
    exact hsw' q χ hχ hq d X Y hd
      (hdH.trans (pow_le_pow_right₀ hH₁ (Nat.le_succ _)))
  refine hII M N F B Q lam (by omega) (by omega) hnlo hnup hMN ?_
    (fun m hm => ?_) (fun n hn => ⟨?_,?_⟩) hsw hQ hl
  · simpa using hminus
  · exact meshGroup_size ((Nat.zero_le M).trans_lt (mem_Ioc.mp hm).1)
      ((mem_Ioc.mp hm).2.trans hMh) (by linarith) b k _ (hs₆ _)
  · exact meshGroup_size ((Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1)
      ((mem_Ioc.mp hn).2.trans hNh) (by linarith) b k _ (hs₆ _)
  · exact hrough T j W n b k s

section
open SingleSmoothHighModulus.Task3Boundary (L loss)

set_option maxHeartbeats 700000 in
private theorem eventually_flex_long_saving (a A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u l₁ u₁ l₂ u₂ : ℕ) (C Q : ℝ) (lam : ℕ → ℝ) (B F G : Arith),
      a ≤ l → u ≤ H → 0 < Q → Q ≤ (H:ℝ)^(5/8:ℝ) → (∀ d : ℕ, 1 ≤ d → |lam d| ≤ 1) →
      (∀ t, B t ≠ 0 → t ∈ Ioc 0 H) →
      (∀ t, 0 < t → t ≤ H → |B t| ≤ L H^6*tau t^6) →
      (∑ t ∈ Ioc 0 H, |B t|) ≤ C*(H:ℝ)^(6/100:ℝ)*L H^6 → C ≤ 1 →
      Monotone F → Monotone G → F 0 = 0 → G 0 = 0 →
      (∀ n, F n ≤ 1+Real.log n) → (∀ n, G n ≤ 1+Real.log n) →
      u₁ ≤ H+1 → u₂ ≤ H+1 →
      (∀ m v w, B m ≠ 0 → v ∈ Ico l₁ u₁ → w ∈ Ico l₂ u₂ →
        F v ≠ 0 → G w ≠ 0 → m*v*w ∈ Ioc l u) →
      |∑ q ∈ sourceModuli a Q, lam q *
        centeredOn a q (Ioc l u)
          (B*(roughInterval (primeRoughProduct H) l₁ u₁ F *
            roughInterval (primeRoughProduct H) l₂ u₂ G))| ≤ (H:ℝ)/Real.log H^A := by
  let J := 6+2+loss (6+6) 0+(A+1)
  obtain ⟨K,hK,hweil⟩ := two_row_weil (1/2000) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  let δ : ℝ := 1/2000
  let θ : ℝ := (5/8)*(3/2+δ)+2*δ+6/100
  have hθ : θ < 1 := by norm_num [θ,δ]
  filter_upwards [eventually_maskCost J (δ := δ) (by norm_num [δ]), hlog.eventually_ge_atTop 18,
    eventually_ge_atTop 2,
    ht.eventually (abl_eventually_logPower_mul_le_rpow (A+8) (C := 2^13*K)
      (η := 1-θ) (by positivity) (by linarith))]
    with H hmask hL hH hcost
  intro l u l₁ u₁ l₂ u₂ C Q lam B F G ha hu hQ hQ' hlam hBS hB hmass hC
    hF hG hF0 hG0 hF' hG' hU₁ hU₂ hP
  let P := primeRoughProduct H
  let D := maskDepth H J
  let w := ablRoughPrimeBound H
  let V := Ioc l u
  let R := sourceModuli a Q
  let old := fun q => centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G))
  let new := fun q => centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G))
  have hV : V ⊆ Ioc a H := fun _ hn =>
    mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hu⟩
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH₀ := zero_lt_one.trans_le hH₁
  have hll : 18 ≤ Real.log H := hL
  have hlog₀ : 0 < Real.log H := by linarith
  have hlog₁ : 1 ≤ Real.log H := by linarith
  have hQH : Q ≤ H := hQ'.trans (Real.rpow_le_self_of_one_le hH₁ (by norm_num))
  have hR : R ⊆ Icc 1 H := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.floor_le_of_le hQH)⟩
  have hcm (q : ℕ) (hq : q ∈ R) : |lam q| ≤ 1 := hlam q (mem_Icc.mp (hR hq)).1
  have hbase (X : Arith) (hx : Monotone X) (hx₀ : X 0 = 0)
      (h : ∀ n, X n ≤ 1+Real.log n) : ∀ n, 0 < n → n ≤ H → |X n| ≤ L H := by
    intro n hn hn'
    rw [abs_of_nonneg (hx₀ ▸ hx (Nat.zero_le n))]
    exact (h n).trans (add_le_add_right
      (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')) 1)
  have he := centered_diff_mask (A := A+1) (b := 6) (D := D) (P := P)
    (F := F) (G := G) (B := B) (l₁ := l₁) (u₁ := u₁) (l₂ := l₂) (u₂ := u₂)
    (by omega : 1 ≤ H) (primeRoughProduct_ne H) hV hR hcm hB
    (hbase F hF hF0 hF') (hbase G hG hG0 hG') (maskDepth_pays H J)
  have hshift : |∑ q ∈ R, lam q*(old q-new q)| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    refine he.trans ?_
    have hpow : Real.log H^A ≤ L H^A := pow_le_pow_left₀ hlog₀.le (by unfold L; linarith) _
    rw [pow_succ]
    apply (div_le_div_iff₀ (by unfold L; positivity) (by positivity)).mpr
    have hl9 : (9:ℝ) ≤ (1/2)*L H := by unfold L; linarith
    have hP0 := mul_le_mul hpow hl9 (by norm_num : (0:ℝ) ≤ 9)
      (pow_nonneg (zero_le_one.trans (SingleSmoothHighModulus.Task3Boundary.one_le_L H (by omega))) _)
    exact (by convert mul_le_mul_of_nonneg_left hP0 (Nat.cast_nonneg (α:=ℝ) H) using 1 <;> ring)
  let S := Ioc 0 H
  let row (q m : ℕ) : ℝ := ∑ v ∈ Ico l₁ u₁, ∑ w' ∈ Ico l₂ u₂,
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D v:ℝ) *
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D w':ℝ) *
        (F v*G w'*hbKernel a q (m*v*w'))
  have hnew (q : ℕ) : new q = ∑ m ∈ S, B m * row q m := by
    dsimp only [new,row]
    have hf (n : ℕ) (hn : signedInterval D P l₁ u₁ F n ≠ 0) : n ∈ Ico l₁ u₁ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hg (n : ℕ) (hn : signedInterval D P l₂ u₂ G n ≠ 0) : n ∈ Ico l₂ u₂ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hp (m v w' : ℕ) (hm : B m ≠ 0) (hv : signedInterval D P l₁ u₁ F v ≠ 0)
        (hw : signedInterval D P l₂ u₂ G w' ≠ 0) : m*v*w' ∈ V :=
      hP m v w' hm (hf _ hv) (hg _ hw) (fun h => hv (by simp [signedInterval,h]))
        (fun h => hw (by simp [signedInterval,h]))
    rw [centered_triple hBS hf hg hp]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w' hw => ?_
    simp only [signedInterval,coe_mk,ite_eq_left hv,ite_eq_left hw]
    ring
  have hnorm (X : Arith) (h : ∀ n, X n ≤ 1+Real.log n) (y : ℕ) (hy : y ≤ H+1) :
      X y ≤ 2*L H := by
    by_cases hy₀ : y=0
    · subst y
      simp only [ArithmeticFunction.map_zero]
      unfold L
      positivity
    have h1 := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hy₀)
      (show (y:ℝ) ≤ 2*H by exact_mod_cast (hy.trans (by omega : H+1 ≤ 2*H)))
    rw [Real.log_mul (by norm_num) hH₀.ne'] at h1
    unfold L
    linarith [h y,Real.log_two_lt_d9]
  have hWpos : 0 ≤ F u₁ ∧ 0 ≤ G u₂ := ⟨hF0 ▸ hF (Nat.zero_le _),hG0 ▸ hG (Nat.zero_le _)⟩
  have hL0 : 0 ≤ L H := by unfold L; linarith
  have hNew : |∑ q ∈ R, lam q*new q| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    have hs : (∑ q ∈ R, lam q * new q) = ∑ m ∈ S, ∑ q ∈ R, lam q * (B m * row q m) := by
      simp_rw [hnew,mul_sum]
      rw [sum_comm]
    rw [hs]
    have hU (m : ℕ) (_ : m ∈ S) :
        |∑ q ∈ R, lam q * (B m * row q m)| ≤
          |B m| * (16*K*Q^(3/2+δ)*((H:ℝ)^δ)^2*L H^2) := by
      have he : (∑ q ∈ R, lam q * (B m * row q m)) = B m * ∑ q ∈ R, lam q * row q m := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul]
      refine mul_le_mul_of_nonneg_left ((hweil hQ hcm P w D m l₁ u₁ l₂ u₂
        (lt_of_lt_of_le Nat.zero_lt_one hmask.1) (primeRoughProduct_factors H) F G hF hG hF0 hG0).trans ?_)
        (abs_nonneg _)
      have hco : ((D+1:ℝ)*(w:ℝ)^D)^2 ≤ ((H:ℝ)^δ)^2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        simpa [D,w] using hmask.2
      calc
        _ ≤ K*Q^(3/2+δ)*((H:ℝ)^δ)^2*(4*(2*L H)*(2*L H)) := by
          dsimp [δ] at hco ⊢
          gcongr <;> first | exact hnorm F hF' u₁ hU₁ | exact hnorm G hG' u₂ hU₂ | exact hWpos.2 | exact mul_nonneg (mul_nonneg (by norm_num) hWpos.1) hWpos.2
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hU).trans ?_)
    rw [← sum_mul]
    have hp : (∑ t ∈ S, |B t|) ≤ (H:ℝ)^(6/100:ℝ)*L H^6 :=
      hmass.trans (calc
        C*(H:ℝ)^(6/100:ℝ)*L H^6 ≤ 1*(H:ℝ)^(6/100:ℝ)*L H^6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hH₀.le _))
            (pow_nonneg hL0 _)
        _ = _ := by rw [one_mul])
    have hqpow : Q^(3/2+δ) ≤ (H:ℝ)^((5/8)*(3/2+δ)) := by
      rw [Real.rpow_mul hH₀.le]
      exact Real.rpow_le_rpow hQ.le hQ' (by dsimp [δ]; positivity)
    have hpoly : L H^8 ≤ 2^8*Real.log H^8 := by
      have h : L H ≤ 2*Real.log H := by unfold L; linarith
      exact (pow_le_pow_left₀ (by unfold L; positivity) h 8).trans_eq (by rw [mul_pow])
    calc
      _ ≤ (H:ℝ)^(6/100:ℝ)*L H^6 * (16*K*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2*L H^2) := by
        gcongr
      _ = (16*K)*L H^8*(H:ℝ)^θ := by
        have hh : (H:ℝ)^θ = (H:ℝ)^(6/100:ℝ)*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2 := by
          rw [← Real.rpow_mul_natCast hH₀.le, ← Real.rpow_add hH₀, ← Real.rpow_add hH₀]
          congr 1
          dsimp [θ]
          ring
        rw [hh,show (8:ℕ)=6+2 by decide,pow_add]
        ring
      _ ≤ (2^12*K)*Real.log H^8*(H:ℝ)^θ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 16*K by positivity))
          (Real.rpow_nonneg hH₀.le θ)
        exact hh.trans_eq (by ring)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hlog₀ _)).mpr
        change (2:ℝ)^13*K*Real.log H^(A+8) ≤ (H:ℝ)^(1-θ) at hcost
        have he := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hH₀.le θ)
        rw [← Real.rpow_add hH₀,sub_add_cancel,Real.rpow_one,pow_add] at he
        have hhalf := mul_le_mul_of_nonneg_left he (show 0 ≤ (1/2:ℝ) by norm_num)
        convert hhalf using 1
        ring
  have hs : (∑ q ∈ R, lam q*old q) =
      (∑ q ∈ R, lam q*(old q-new q)) + (∑ q ∈ R, lam q*new q) := by
    simp only [mul_sub,sum_sub_distrib,sub_add_cancel]
  change |∑ q ∈ R, lam q*old q| ≤ _
  rw [hs]
  exact (abs_add_le _ _).trans ((add_le_add hshift hNew).trans_eq (by ring))

set_option maxHeartbeats 500000 in
private theorem eventually_flex_long_cells (a A W : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)) (s : Finset (Slot j)),
      meshInterior H W l u k → s.Nonempty → s.card ≤ 2 →
      (∀ i ∈ s, smoothSlot i) → (hbLength b sᶜ:ℝ) < (H:ℝ)^(6/100:ℝ) →
      ∀ Q (lam : ℕ → ℝ), 0 < Q → Q ≤ (H:ℝ)^(5/8:ℝ) → (∀ d : ℕ, 1 ≤ d → |lam d| ≤ 1) →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_flex_long_saving a A, eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 94/100 by norm_num)).eventually_ge_atTop 64)]
    with H hsave hH hL h64
  intro l u ha hu j hj hj' b k s hk hs hs' hsm hlen Q lam hQ hQ' hlam
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  let B := meshGroup (T := T) (P := P) b k sᶜ
  have hc : sᶜ.card ≤ 6 := by
    have h := card_le_univ sᶜ
    rw [slot_card hj] at h
    omega
  have hlog1 : 1 ≤ Real.log H := hL
  have hL' : 0 ≤ L H := by unfold L; linarith
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hpow : 64*(H:ℝ)^(6/100:ℝ) ≤ H := by
    refine (mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hH₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hH₀,show (94/100+6/100:ℝ)=1 by norm_num,Real.rpow_one]
  have hBS (t : ℕ) (ht : B t ≠ 0) : t ∈ Ioc 0 H := by
    have hb := (meshGroup_support hH b k sᶜ ht).2.2.2
    have hp : (2:ℕ)^sᶜ.card ≤ 64 := (Nat.pow_le_pow_right (by decide) hc).trans (by decide)
    refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun h => ht (h ▸ ArithmeticFunction.map_zero)),?_⟩
    exact_mod_cast (show (t:ℝ) ≤ H from
      (by exact_mod_cast hb.trans (Nat.mul_le_mul_right _ hp) : (t:ℝ) ≤ 64*(hbLength b sᶜ:ℝ)).trans
        ((mul_le_mul_of_nonneg_left hlen.le (by norm_num)).trans hpow))
  have hB (t : ℕ) (ht : 0 < t) (ht' : t ≤ H) : |B t| ≤ L H^6*tau t^6 := by
    have he := meshGroup_size (T:=T) (P:=P) ht ht' hlog1 b k sᶜ hc
    rw [mul_pow] at he
    refine he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ?_ 6) ?_)
    · unfold L; linarith
    · positivity
  have hM : (∑ t ∈ Ioc 0 H, |B t|) ≤ 1*(H:ℝ)^(6/100:ℝ)*L H^6 := by
    rw [one_mul]
    apply (meshGroup_l1 (T:=T) (P:=P) le_rfl hlog1 b k sᶜ).trans
    have hp : Real.log H^sᶜ.card ≤ L H^6 :=
      (pow_le_pow_right₀ hlog1 hc).trans (pow_le_pow_left₀ (by linarith) (by unfold L; linarith) _)
    exact mul_le_mul hlen.le hp (pow_nonneg (by linarith) _) (Real.rpow_nonneg hH₀.le _)
  have hsplit := meshBox_split (T:=T) (P:=P) b k s
  have hsc : 1 ≤ s.card := card_pos.mpr hs
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with hsingle | htwo
  · obtain ⟨i,hi⟩ := card_eq_one.mp hsingle
    subst s
    obtain ⟨l₁,u₁,F,hF,hF0,hU,hF',hsub,hEq⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i
      (hsm i (mem_singleton_self _))
    have hbox : hbMeshBox (T:=T) (P:=P) W b k =
        B * (roughInterval P l₁ u₁ F * roughInterval P 1 2 zeta) := by
      rw [roughInterval_unit,mul_one,hsplit, mul_comm B,← hEq,meshGroup,prod_singleton]
    rw [hbox]
    refine hsave l u l₁ u₁ 1 2 1 Q lam B F zeta ha hu hQ hQ' hlam hBS hB hM le_rfl
      hF smooth_unit_profile.1 hF0 smooth_unit_profile.2.1 hF' smooth_unit_profile.2.2 hU (by omega) ?_
    intro m v w hm hv hw _ _
    have he : w = 1 := by have := mem_Ico.mp hw; omega
    rw [he,mul_one]
    exact long_cell_single_support hH b k hk i hm (hsub hv)
  · obtain ⟨i,i',hii',hi⟩ := card_eq_two.mp htwo
    subst s
    obtain ⟨l₁,u₁,F,hF,hF0,hU,hF',hsub,hEq⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i
      (hsm i (by simp))
    obtain ⟨l₂,u₂,G,hG,hG0,hU',hG',hsub',hEq'⟩ := meshAtom_roughInterval (T:=T) (P:=P) hH b k i'
      (hsm i' (by simp))
    have hbox : hbMeshBox (T:=T) (P:=P) W b k =
        B * (roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G) := by
      rw [hsplit,mul_comm B,← hEq,← hEq',meshGroup,prod_insert (by simpa using hii'),prod_singleton]
    rw [hbox]
    refine hsave l u l₁ u₁ l₂ u₂ 1 Q lam B F G ha hu hQ hQ' hlam hBS hB hM le_rfl
      hF hG hF0 hG0 hF' hG' hU hU' ?_
    intro m v w hm hv hw _ _
    exact long_cell_two_support hH b k hk i i' hii' hm (hsub hv) (hsub' hw)

end

set_option maxHeartbeats 500000 in
private theorem eventually_flex_all_cells {L : ℕ} (hGRH : Goldbach.GRH) (hII : FlexTypeII L)
    (a A W : ℕ) (ha : 1 ≤ a) (hW : 1 ≤ W) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ 3) (b : Slot j → Fin (depth H))
      (k : Slot j → Fin (r3Count H W)),
      meshInterior H W l u k → ∀ Q lam, 0 < Q → Q ≤ (H:ℝ)^(5/8-η) → Flexible η L H Q lam →
        |∑ q ∈ sourceModuli a Q, lam q *
          centeredOn a q (Ioc l u)
            (hbMeshBox (T := Nat.nthRoot 3 H) (P := primeRoughProduct H) W b k)| ≤
          (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_flex_bilinear_cells hGRH hII a A W ha hW hη hη',
    eventually_flex_long_cells a A W, eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show (0:ℝ) < 1/1000 by norm_num)).eventually_ge_atTop 128)]
    with H hshort hlong hH h128
  intro l u hal hlu hu j hj hj' b k hk Q lam hQ hQ' hlam
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  by_cases hz : ∀ n ∈ Ioc l u, hbMeshBox (T:=T) (P:=P) W b k n = 0
  · have he (q : ℕ) : centeredOn a q (Ioc l u) (hbMeshBox (T:=T) (P:=P) W b k) = 0 :=
      sum_eq_zero fun n hn => by rw [hz n hn,zero_mul]
    simp only [he,mul_zero,sum_const_zero,abs_zero]
    positivity
  push Not at hz
  obtain ⟨n,hn,hne⟩ := hz
  have hx : meshGroup (T:=T) (P:=P) b k univ n ≠ 0 := hne
  have hs := meshGroup_support hH b k univ hx
  have hhi : hbLength b univ ≤ H := hs.2.2.1.trans ((mem_Ioc.mp hn).2.trans hu)
  have hnt : H ≤ 2*n := by have := hlu.trans_lt (mem_Ioc.mp hn).1; omega
  have h64 : (2:ℕ)^(univ : Finset (Slot j)).card ≤ 64 := by
    rw [card_univ,slot_card hj]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 6)).trans (by decide)
  have hbig : (H:ℝ) ≤ 128*(hbLength b univ:ℝ) := by
    exact_mod_cast hnt.trans ((Nat.mul_le_mul_left 2
      (hs.2.2.2.trans (Nat.mul_le_mul_right _ h64))).trans_eq (by ring))
  have hH₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlo : (H:ℝ)^(999/1000:ℝ) ≤ hbLength b univ := by
    rw [show (999/1000:ℝ)=1-1/1000 by norm_num,Real.rpow_sub hH₀,Real.rpow_one,
      div_le_iff₀ (by positivity)]
    exact hbig.trans ((mul_le_mul_of_nonneg_right h128
      (Nat.cast_nonneg (α:=ℝ) (hbLength b univ))).trans_eq (mul_comm _ _))
  obtain ⟨f,_,hf⟩ := meshGroup_factorization b k univ hx
  have hcut (i : Fin j) : 2^(b (.inr (.inl i))).val ≤ T := by
    let z : Slot j := .inr (.inl i)
    have hh := band_mem (hf z (mem_univ z)).2
    have hne' : sift P (WnqmGoldbach19.HeathBrown.truncatedMoebius T) (f z) ≠ 0 := hh.2.2
    by_cases h : f z ≤ T
    · exact hh.1.trans h
    · exact (hne' (by simp [WnqmGoldbach19.HeathBrown.truncatedMoebius_apply,h])).elim
  rcases classify_dyadic_lengths hH hj hj' b hlo hhi hcut with hb|hc
  · obtain ⟨s,hs₁,hs₂,hs₃⟩ := hb
    exact hshort l u hlu hu j hj hj' b k s hk hs₁ hs₂ hs₃ Q lam hQ' hlam
  · obtain ⟨s,hs₁,hs₂,hs₃,hs₄⟩ := hc
    have hQ'' : Q ≤ (H:ℝ)^(5/8:ℝ) := hQ'.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) (by linarith))
    exact hlong l u hal hu j hj hj' b k s hk hs₁ hs₂ hs₃ hs₄ Q lam hQ hQ'' hlam.abs_le

set_option maxHeartbeats 600000 in
private theorem eventually_flex_mask_saving (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (a l u : ℕ) (Q : ℝ) (lam : ℕ → ℝ),
      a ≤ l → u ≤ H → Q ≤ H → (∀ d : ℕ, 1 ≤ d → |lam d| ≤ 1) →
      |(∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u) vonMangoldt) -
       (∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u)
         (sift (primeRoughProduct H) vonMangoldt))| ≤ (H:ℝ)/Real.log H^A := by
  let J := 2*sparseExponent A
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_sparse A, hlog.eventually_ge_atTop 3, hlog.eventually_ge_atTop (Real.exp 2),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (J+2) (C:=1) (η:=3/4)
      (by norm_num) (by norm_num))] with H hs hL hlog₂ hpow
  intro a l u Q lam ha hu hQ hlam
  let R := sourceModuli a Q
  let D := deletedPrimePowers H l u
  let f : ℕ → ℝ := fun n => vonMangoldt n - sift (primeRoughProduct H) vonMangoldt n
  have hL' : 3 ≤ Real.log H := hL
  have hL₁ : 1 ≤ Real.log H := by linarith
  have hL₀ : 0 < Real.log H := by linarith
  have hH₀ : 0 < (H:ℝ) := by
    by_contra h
    have h' : (H:ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [h',Real.log_zero] at hL'
    linarith
  have hw : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/4:ℝ) := by
    refine (Nat.floor_le (Real.exp_nonneg _)).trans ?_
    rw [Real.rpow_def_of_pos hH₀]
    apply Real.exp_le_exp.mpr
    have hb : (2:ℝ) ≤ Real.log (Real.log H) := by
      have hl := Real.log_le_log (Real.exp_pos 2) hlog₂
      rwa [Real.log_exp] at hl
    apply (div_le_iff₀ (by positivity : 0 < Real.log (Real.log H)^2)).mpr
    have hsquare : (4:ℝ) ≤ Real.log (Real.log H)^2 := by
      exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hb 2)
    have he := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ Real.log H*(1/4:ℝ) by positivity)
    nlinarith only [he]
  have hD : (D.card:ℝ) ≤ H/Real.log H^J := by
    calc
      _ ≤ (ablRoughPrimeBound H:ℝ)*(Nat.log 2 H:ℝ) := by exact_mod_cast deletedPrimePowers_card hu
      _ ≤ (H:ℝ)^(1/4:ℝ)*Real.log H^2 := by
        apply mul_le_mul hw _ (Nat.cast_nonneg _) (Real.rpow_nonneg hH₀.le _)
        exact (by change (Nat.log 2 H:ℝ) ≤ (((Nat.log 2 H+1:ℕ):ℝ)); exact_mod_cast Nat.le_succ _ :
          (Nat.log 2 H:ℝ) ≤ (depth H:ℝ)).trans (depth_le_log_sq hL)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
        have hp := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hH₀.le (1/4:ℝ))
        rw [← Real.rpow_add hH₀,show (1/4+3/4:ℝ)=1 by norm_num,Real.rpow_one,pow_add,one_mul] at hp
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hp
  have he : weightedOn a R D lam f =
      (∑ q ∈ R, lam q * centeredOn a q (Ioc l u) vonMangoldt) -
       ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (sift (primeRoughProduct H) vonMangoldt) := by
    simp only [weightedCentered_eq,weightedOn,← sum_sub_distrib,← sub_mul]
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    have h : ¬ (¬ n.Coprime (primeRoughProduct H) ∧ vonMangoldt n ≠ 0) :=
      fun hc => hn' (mem_filter.mpr ⟨hn,hc⟩)
    by_cases hc : n.Coprime (primeRoughProduct H)
    · dsimp only [f]
      rw [sift_apply,ite_eq_left hc,sub_self,zero_mul]
    · have hz : vonMangoldt n = 0 := by tauto
      simp [f,hz]
  rw [← he]
  refine hs a D R lam f ?_ (sourceModuli_subset hQ)
    (fun q hq => hlam q (mem_Icc.mp (sourceModuli_subset hQ hq)).1) hD ?_
  · intro n hn
    have hi := (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hu⟩
  · intro n hn
    have hi := (mem_filter.mp hn).1
    have hn₀ : 0 < n := (Nat.zero_le l).trans_lt (mem_Ioc.mp hi).1
    have hnH : n ≤ H := (mem_Ioc.mp hi).2.trans hu
    have htau : 1 ≤ tau n := by
      unfold tau
      exact_mod_cast card_pos.mpr ⟨n,Nat.mem_divisors_self n hn₀.ne'⟩
    rw [show f n = vonMangoldt n by dsimp only [f]; rw [sift_apply,ite_eq_right (mem_filter.mp hn).2.1,sub_zero],
      abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ Real.log n := vonMangoldt_le_log
      _ ≤ Real.log H := Real.log_le_log (by exact_mod_cast hn₀) (by exact_mod_cast hnH)
      _ ≤ 2*Real.log H^6*tau n^6 := by
        have h := pow_le_pow_right₀ hL₁ (show 1 ≤ 6 by decide)
        have ht' := one_le_pow₀ htau (n:=6)
        rw [pow_one] at h
        nlinarith only [h,mul_le_mul_of_nonneg_left ht' (pow_nonneg hL₀.le 6),hL₀]

set_option maxHeartbeats 900000 in
private theorem eventually_flex_sifted_shell {L : ℕ} (hGRH : Goldbach.GRH) (hII : FlexTypeII L)
    (a A : ℕ) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → Flexible η L H Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u)
        (sift (primeRoughProduct H) vonMangoldt)| ≤ (H:ℝ)/Real.log H^A := by
  let B := A+15
  let W := 2*sparseExponent (B+1)+1+2
  let D := (W+2)*6
  let C := B+1+D
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_flex_all_cells hGRH hII a C W ha (by unfold W; omega) hη hη',
    eventually_sparse (B+1), eventually_meshBoundary_small (B+1), eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with H hcell hsparse hsmall hH hL
  intro l u hal hlu hu Q lam hQ hlam
  let R := sourceModuli a Q
  let T := Nat.nthRoot 3 H
  let P := primeRoughProduct H
  let V := Ioc l u
  have hL' : 3 ≤ Real.log H := hL
  have hL₀ : 0 < Real.log H := by linarith
  have hL₁ : 1 ≤ Real.log H := by linarith
  by_cases hQ₀ : 0 < Q
  swap
  · have hQR : R = ∅ := by
      have hf : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simp [R,sourceModuli,hf]
    rw [show sourceModuli a Q = ∅ from hQR,sum_empty,abs_zero]
    positivity
  by_cases hlu' : l ≤ u
  swap
  · simp only [Ioc_eq_empty_of_le (le_of_not_ge hlu'),centeredOn,sum_empty,mul_zero,sum_const_zero,abs_zero]
    positivity
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  have hHR : Q ≤ H := hQ.trans (Real.rpow_le_self_of_one_le hH₁ (by linarith))
  have hR : R ⊆ Icc 1 H := sourceModuli_subset hHR
  have hc (q : ℕ) (hq : q ∈ R) : |lam q| ≤ 1 := hlam.abs_le q (mem_Icc.mp (hR hq)).1
  have hV : V ⊆ Icc 1 H := fun _ hn =>
    mem_Icc.mpr ⟨(ha.trans hal).trans (mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2.trans hu⟩
  have hbox (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) (b : Slot j → Fin (depth H)) :
      |∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b)| ≤ (H:ℝ)/Real.log H^B := by
    let S := (univ : Finset (Slot j → Fin (r3Count H W))).filter (meshInterior H W l u)
    let Y := ∑ k ∈ S, ∑ q ∈ R, lam q * centeredOn a q V (hbMeshBox (T:=T) (P:=P) W b k)
    have hsmall' := hsmall (2*j) l u (by omega) hlu' hu
    have htr : |(∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b))-Y| ≤
        (H:ℝ)/Real.log H^(B+1) :=
      mesh_boundary_error hH hL₁ hal hu hj hj' b (B+1)
        (fun U f hU hcard hf => hsparse a U R lam f hU hR hc hcard hf) hsmall'
    have hcard : (S.card:ℝ) ≤ Real.log H^D := by
      have ht : S.card ≤ (r3Count H W)^(2*j) := by
        simpa [Fintype.card_fun,slot_card hj] using card_filter_le (univ : Finset (Slot j → Fin (r3Count H W)))
          (meshInterior H W l u)
      calc
        _ ≤ ((r3Count H W:ℕ):ℝ)^(2*j) := by exact_mod_cast ht
        _ ≤ (Real.log H^(W+2))^(2*j) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hL' W) _
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hL₁ (Nat.mul_le_mul_left _ (by omega))
    have hY : |Y| ≤ (H:ℝ)/Real.log H^(B+1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k ∈ S, (H:ℝ)/Real.log H^C := by
          refine sum_le_sum fun k hk => ?_
          exact hcell l u hal hlu hu j hj hj' b k (mem_filter.mp hk).2 Q lam hQ₀ hQ hlam
        _ = (S.card:ℝ)*(H/Real.log H^C) := by simp
        _ ≤ Real.log H^D*(H/Real.log H^C) := by gcongr
        _ = _ := Pascal.Prime.cell_log_budget _ _ hL₁ (B+1) D
    have hn := abs_add_le ((∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b))-Y) Y
    rw [sub_add_cancel] at hn
    refine hn.trans ((add_le_add htr hY).trans ?_)
    rw [pow_succ,← div_div]
    have hl₂ : 2/Real.log H ≤ 1 := (div_le_one hL₀).mpr (by linarith)
    calc
      _ = (H/Real.log H^B)*(2/Real.log H) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hl₂
  have he : (∑ q ∈ R, lam q * centeredOn a q V (sift P vonMangoldt)) =
      ∑ j ∈ Icc 1 3, (-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ) *
        ∑ b : Slot j → Fin (depth H), ∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b) := by
    simp only [centeredHB hV,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun _ _ => by ring
  have hjb (j : ℕ) (hj : j ∈ Icc 1 3) :
      |(-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ) *
        ∑ b : Slot j → Fin (depth H), ∑ q ∈ R, lam q * centeredOn a q V (hbBox H T P j b)| ≤
        3*(Real.log H^12*(H/Real.log H^B)) := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hcard : (Fintype.card (Slot j → Fin (depth H)):ℝ) ≤ Real.log H^12 := by
      rw [Fintype.card_fun,Fintype.card_fin,slot_card hj₁,Nat.cast_pow]
      exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) (depth_le_log_sq hL) _).trans_eq
        (pow_mul _ _ _).symm).trans (pow_le_pow_right₀ hL₁ (by omega))
    have hC : |(-1:ℝ)^(j-1)*(Nat.choose 3 j:ℝ)| ≤ 3 := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      interval_cases j <;> norm_num [Nat.choose]
    rw [abs_mul]
    apply mul_le_mul hC _ (abs_nonneg _) (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b : Slot j → Fin (depth H), (H:ℝ)/Real.log H^B :=
        sum_le_sum fun b _ => hbox j hj₁ hj₂ b
      _ = (Fintype.card (Slot j → Fin (depth H)):ℝ)*(H/Real.log H^B) := by simp
      _ ≤ _ := by gcongr
  change |∑ q ∈ R, lam q * centeredOn a q V (sift P vonMangoldt)| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hjb).trans ?_)
  rw [sum_const,nsmul_eq_mul,show (Icc 1 3 : Finset ℕ).card = 3 by decide]
  exact Pascal.Prime.shell_log_budget _ _ hL (Nat.cast_nonneg _) A

theorem eventually_flex_shell {L : ℕ} (hGRH : Goldbach.GRH) (hII : FlexTypeII L)
    (a A : ℕ) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u : ℕ), a ≤ l → H/2 ≤ l → u ≤ H →
    ∀ Q lam, Q ≤ (H:ℝ)^(5/8-η) → Flexible η L H Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * centeredOn a q (Ioc l u) vonMangoldt| ≤
        (H:ℝ)/Real.log H^A := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_flex_sifted_shell hGRH hII a (A+1) ha hη hη',
    eventually_flex_mask_saving (A+1), hlog.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with H hs hm hL hH
  intro l u hal hlu hu Q lam hQ hlam
  let R := sourceModuli a Q
  let X := ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) vonMangoldt
  let Y := ∑ q ∈ R, lam q * centeredOn a q (Ioc l u) (sift (primeRoughProduct H) vonMangoldt)
  have hQ' : Q ≤ H := hQ.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hH) (by linarith))
  have hh : |X-Y| ≤ (H:ℝ)/Real.log H^(A+1) := hm a l u Q lam hal hu hQ' hlam.abs_le
  have he : |Y| ≤ (H:ℝ)/Real.log H^(A+1) := hs l u hal hlu hu Q lam hQ hlam
  have ht := abs_add_le (X-Y) Y
  rw [sub_add_cancel] at ht
  change |X| ≤ _
  refine ht.trans ((add_le_add hh he).trans ?_)
  have hL' : 2 ≤ Real.log H := hL
  have hL₀ : 0 < Real.log H := by linarith
  rw [pow_succ,← div_div]
  calc
    _ = (H/Real.log H^A)*(2/Real.log H) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hL₀).mpr hL')

end
end Pascal.Prime
