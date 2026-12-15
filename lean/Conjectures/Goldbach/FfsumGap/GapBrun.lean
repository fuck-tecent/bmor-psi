import Conjectures.Goldbach.FfsumGap.GapLight
import Conjectures.Goldbach.FfsumGap.GapPower

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64BrunReindex -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunReindexfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z k : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
abbrev goldbachGatedBracket (n : ℕ) (H : K[X]) (A B : K[X] → ℝ) : ℝ :=
  movingGatedBracket (n-gapN) H A B

set_option maxHeartbeats 4000000 in
def goldbachCofactorCell (n : ℕ) (H : K[X]) (d e : ℕ) : ℝ :=
  goldbachGatedBracket n H (movingMuRow (n-gapN-d)) (movingMuRow (n-e))

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem brun_short_complement (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n) :
    ∀ F : MonicDegK K (n-gapN), (F.val+H).Monic ∧ (F.val+H).natDegree=n := by
  have gp := gap_pos
  intro F
  have hd : F.val.degree < H.degree := by
    rw [degree_eq_natDegree F.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,F.property.2,hH]
    exact (WithBot.coe_lt_coe (α:=ℕ)).mpr (by omega : n-gapN < n)
  refine ⟨by rw [add_comm]; exact hm.add_of_left hd,?_⟩
  rw [add_comm,natDegree_add_eq_left_of_degree_lt hd,hH]

set_option maxHeartbeats 4000000 in
theorem goldbach_cofactor_plain (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-gapN) (he : e ≤ n) :
    goldbachCofactorCell n H d e =
      goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e) := by
  have gp := gap_pos
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hgm,hgd⟩ := brun_short_complement hn hm hH F
  rw [compactBrunRow_mu F.property.1 F.property.2 hd,compactBrunRow_mu hgm hgd he]

set_option maxHeartbeats 4000000 in
def goldbachBrunFour (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  let I := compactBrunBand K y z
  ∑ k ∈ range (24*u*z+1),
    (goldbachGatedBracket n H (compactBrunDown I (24*u) d k) (compactBrunPlain e) +
     goldbachGatedBracket n H (compactBrunShort I (24*u) d) (compactBrunDown I (24*u) e k) +
     goldbachGatedBracket n H (compactBrunUp I (24*u) d k) (compactBrunShort I (24*u) e) +
     goldbachGatedBracket n H (compactBrunDouble I (24*u) d) (compactBrunUp I (24*u) e k))

set_option maxHeartbeats 4000000 in
def goldbachBrunRestoration (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  ∑ F : MonicDegK K (n-gapN), if IsCoprime H F.val then
    compactBrunCorrection (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0

set_option maxHeartbeats 4000000 in
private theorem gb_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  have gp := gap_pos
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem goldbachBrunFour_eq (n d e u y z : ℕ) (H : K[X]) :
    goldbachBrunFour n d e u y z H =
      ∑ F : MonicDegK K (n-gapN), if IsCoprime H F.val then
        compactBrunFourAt (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0 := by
  have gp := gap_pos
  unfold goldbachBrunFour compactBrunFourAt goldbachGatedBracket movingGatedBracket
  simp only [gb_brun_ite_sum,sum_comm (s := (univ : Finset (MonicDegK K (n-gapN))))]
  apply sum_congr rfl
  intro k _
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val <;> simp only [h,ite_true,ite_false,add_zero]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_reindex (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-gapN) (he : e ≤ n) (hfit : 24*u*z ≤ min d e) :
    goldbachCofactorCell n H d e =
      compactBrunFifth (n-gapN) d e u y z H -
        goldbachBrunFour n d e u y z H + goldbachBrunRestoration n d e u y z H := by
  have gp := gap_pos
  let I := compactBrunBand K y z
  rw [goldbach_cofactor_plain hn hm hH hd he,compactBrun_fifth_eq_bracket,goldbachBrunFour_eq,
    goldbachBrunRestoration]
  simp only [goldbachGatedBracket,movingGatedBracket,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hg,_⟩ := brun_short_complement hn hm hH F
  have hI (P : K[X]) (hp : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hm,hi,_,hz⟩ := mem_compactBrunBand.mp hp
    exact ⟨hm,hi,hz⟩
  by_cases hc : IsCoprime H F.val
  · simp only [hc,ite_true]
    exact compactBrun_pointwise hI F.property.1 hg
      ((le_min_iff.mp hfit).1) ((le_min_iff.mp hfit).2)
  · simp [hc]

set_option maxHeartbeats 4000000 in
def goldbachThinSeam (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧
    (p.1:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧
    p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4

end
end SuperPolyChar2.Gap


/- Source Part64BrunFifth -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunFifthfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem gb_brun_fifth_inner [CharP K 2] {D M h : K[X]} {n u y z : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hh : h ≠ 0) (hsize : D.natDegree+M.natDegree+h.natDegree ≤ qK K ^ y)
    (hn : 1 ≤ n) (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hzn : z ≤ n)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |compactBrunFifthInner n u y z D M h| ≤
      (qK K:ℝ)^(n - (D.natDegree + M.natDegree)) * compactBrunInnerFactor y z n := by
  have gp := gap_pos
  let I := compactBrunBand K y z
  have hi : I ⊆ smoothPrimesK K z := compactBrunBand_subset y z
  have hw := mul_ne_zero (mul_ne_zero hD.ne_zero hM.ne_zero) hh
  have hdw : (D*M*h).natDegree ≤ qK K ^ y := by
    rw [natDegree_mul (mul_ne_zero hD.ne_zero hM.ne_zero) hh, natDegree_mul hD.ne_zero hM.ne_zero]
    exact hsize
  have hem := compactBrun_inner_product hy hz hw hdw
  have hm := compactBrun_actual_tail I hD hM hc hu hn ht hzn hi budget
  rw [card_compactCRTLayer_coprime h hD hM hc (by omega), Nat.cast_pow] at hm
  unfold compactBrunFifthInner
  calc
    _ ≤ ∑ F ∈ compactCRTLayer n D M h,
        compactBrunWeight I (24*u) D F.val * compactBrunWeight I (24*u) M (F.val+h) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro F _
      have hfac := mul_nonneg (compactBrunWeight_nonneg hi u hD F.val)
        (compactBrunWeight_nonneg hi u hM (F.val+h))
      rw [abs_mul,abs_of_nonneg hfac]
      apply mul_le_of_le_one_left hfac
      split
      · rw [abs_mul]
        have hf (A : K[X]) : |(muK A : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one A
        exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
      · simp
    _ ≤ _ := by
      rw [compactBrunInnerFactor,mul_add,add_comm]
      exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hm)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hem (by positivity)))

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_le [CharP K 2] {h : K[X]} {n i j u y z : ℕ}
    (hh : h ≠ 0) (hsize : i+j+h.natDegree ≤ qK K ^ y)
    (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hi : z ≤ i) (hj : z ≤ j)
    (hbi : 2*((24*u)*z) ≤ i) (hbj : 2*((24*u)*z) ≤ j)
    (budget : i+j+2*((24*u)*z) ≤ n) :
    |compactBrunFifth n i j u y z h| ≤
      (qK K:ℝ)^n * (compactBrunOuterFactor y z i * compactBrunOuterFactor y z j *
        compactBrunInnerFactor y z n) := by
  have gp := gap_pos
  let w := compactBrunWeight (compactBrunBand K y z) (24*u) 1
  have hp (F : K[X]) : 0 ≤ w F := compactBrunWeight_nonneg (compactBrunBand_subset y z) u monic_one F
  have hi' : i ≤ 2^u := by omega
  have hj' : j ≤ 2^u := by omega
  have hs : 0 ≤ compactBrunInnerFactor y z n := by unfold compactBrunInnerFactor; positivity
  let B := (qK K:ℝ)^(n - (i+j)) * compactBrunInnerFactor y z n
  have hb : 0 ≤ B := mul_nonneg (by positivity) hs
  unfold compactBrunFifth
  calc
    _ ≤ ∑ D : MonicDegK K i, ∑ M : MonicDegK K j, (w D.val * w M.val) * B := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro D _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro M _
      have hw := mul_nonneg (hp D.val) (hp M.val)
      split
      · rename_i hcop
        rw [abs_mul,abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have hiD := D.property.2
        have hjM := M.property.2
        have hf := gb_brun_fifth_inner D.property.1 M.property.1 hcop.1 hcop.2 hh
          (by rwa [hiD,hjM]) (by omega) ht hy hz (by omega) (by omega)
        rw [hiD,hjM] at hf
        exact hf
      · rw [abs_zero]
        exact mul_nonneg hw hb
    _ = ((∑ D : MonicDegK K i, w D.val) * (∑ M : MonicDegK K j, w M.val)) * B := by
      rw [sum_mul_sum]
      simp only [sum_mul]
    _ ≤ (((qK K:ℝ)^i * compactBrunOuterFactor y z i) *
        ((qK K:ℝ)^j * compactBrunOuterFactor y z j)) * B := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact mul_le_mul (compactBrun_outer_le hy hz hi hi' hbi) (compactBrun_outer_le hy hz hj hj' hbj)
        (sum_nonneg (fun _ _ => hp _)) (by unfold compactBrunOuterFactor; positivity)
    _ = _ := by
      dsimp [B]
      have he : (qK K:ℝ)^n = (qK K:ℝ)^i * (qK K:ℝ)^j * (qK K:ℝ)^(n - (i+j)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show i+j ≤ n by omega)]
      have shuffle (a b c X Y Z : ℝ) : a*X*(b*Y)*(c*Z) = a*b*c*(X*Y*Z) := by ring
      rw [he]
      exact shuffle _ _ _ _ _ _

set_option maxHeartbeats 4000000 in
private theorem gb_brun_ratio {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((30*u^4:ℕ):ℝ) / ((n/u^3+1:ℕ):ℝ) ≤ 30 * (u:ℝ)^7 / n := by
  have gp := gap_pos
  have hd : (n:ℝ) ≤ (u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ n (by positivity : 0 < u^3)).le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn']
  calc
    _ ≤ ((30*u^4:ℕ):ℝ) * ((u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by push_cast; ring

set_option maxHeartbeats 4000000 in
private theorem gb_brun_outer_rate {n i u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hi : n ≤ 10*i) :
    compactBrunOuterFactor (30*u^4) (n/u^3) i ≤
      (30 * Real.exp 4 + 20 * Real.exp 33) * (u:ℝ)^7 / n := by
  have gp := gap_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hl : (n:ℝ) ≤ 10*(i:ℝ)^63 := by
    calc
      _ ≤ 10*(i:ℝ) := by exact_mod_cast hi
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_self_pow₀ hi' (by decide)
  have he : 2 * Real.exp 33 / (i:ℝ)^63 ≤ 20 * Real.exp 33 * (u:ℝ)^7 / n := by
    apply (div_le_div_iff₀ (by positivity) hn').mpr
    have hle : (n:ℝ) ≤ (u:ℝ)^7 * (10*(i:ℝ)^63) :=
      hl.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu'))
    calc
      _ ≤ 2 * Real.exp 33 * ((u:ℝ)^7 * (10*(i:ℝ)^63)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  exact (add_le_add (mul_le_mul_of_nonneg_left (gb_brun_ratio hn hu) (Real.exp_pos 4).le) he).trans
    (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
private theorem gb_brun_inner_rate {n u : ℕ} (hn : 2*gapN ≤ n) (hu : 1 ≤ u) :
    compactBrunInnerFactor (30*u^4) (n/u^3) (n-gapN) ≤
      (900 * Real.exp 9 + 8 * Real.exp 33) * (u:ℝ)^14 / (n:ℝ)^2 := by
  have gp := gap_pos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  let N := n-gapN
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from by dsimp only [N]; omega)
  have hln : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show n ≤ 2*N from by dsimp only [N]; omega)
  have hpow : (n:ℝ)^2 ≤ 4*(N:ℝ)^63 := by
    exact (pow_le_pow_left₀ (by positivity) hln 2).trans
      ((le_of_eq (by ring : (2*(N:ℝ))^2 = 4*(N:ℝ)^2)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide)) (by norm_num)))
  have he : 2 * Real.exp 33 / (N:ℝ)^63 ≤ 8 * Real.exp 33 * (u:ℝ)^14 / (n:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hle : (n:ℝ)^2 ≤ (u:ℝ)^14*(4*(N:ℝ)^63) :=
      hpow.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu'))
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*Real.exp 33)).trans_eq (by ring)
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (gb_brun_ratio (by omega) hu) 2) (Real.exp_pos 9).le) he).trans (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
def goldbachBrunFifthConstant : ℝ :=
  (30*Real.exp 4 + 20*Real.exp 33)^2 * (900*Real.exp 9 + 8*Real.exp 33)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_rate [CharP K 2] {H : K[X]} {n d e u : ℕ}
    (hh : H ≠ 0) (hH : H.natDegree=n)
    (hn : 2*gapN ≤ n) (hu : 1 ≤ u) (ht : n ≤ 2^u)
    (hi : n ≤ 10*d) (hj : n ≤ 10*e)
    (hz : 30*u^4 ≤ n/u^3)
    (hbi : 2*((24*u)*(n/u^3)) ≤ d) (hbj : 2*((24*u)*(n/u^3)) ≤ e)
    (budget : d+e+2*((24*u)*(n/u^3)) ≤ n-gapN) :
    |compactBrunFifth (n-gapN) d e u (30*u^4) (n/u^3) H / (qK K:ℝ)^(n-gapN)| ≤
      goldbachBrunFifthConstant*(u:ℝ)^28/(n:ℝ)^4 := by
  have gp := gap_pos
  have hy : 1 ≤ 30*u^4 := by have : 1 ≤ u^4 := one_le_pow₀ hu; omega
  have hs : d+e+H.natDegree ≤ qK K ^ (30*u^4) := by
    have hu4 : u ≤ u^4 := le_self_pow₀ hu (by decide)
    calc
      _ ≤ 2*2^u := by omega
      _ = 2^(u+1) := (pow_succ' _ _).symm
      _ ≤ 2^(30*u^4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left two_le_qK _
  have hz' : n/u^3 ≤ 2*((24*u)*(n/u^3)) := by
    have h := Nat.mul_le_mul_right (n/u^3) (show 1 ≤ 24*u by omega)
    rw [one_mul] at h
    omega
  have hw := goldbach_brun_fifth_le hh hs (show n-gapN ≤ 2^u by omega)
    hy hz (hz'.trans hbi) (hz'.trans hbj) hbi hbj budget
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  have hp (k : ℕ) : 0 ≤ compactBrunOuterFactor (30*u^4) (n/u^3) k := by
    unfold compactBrunOuterFactor
    positivity
  have ha := mul_le_mul (gb_brun_outer_rate (by omega) hu hi) (gb_brun_outer_rate (by omega) hu hj)
    (hp e) (by positivity)
  have hb := mul_le_mul ha (gb_brun_inner_rate hn hu)
    (by unfold compactBrunInnerFactor; positivity) (by positivity)
  apply hw.trans ((mul_le_mul_of_nonneg_left hb (pow_pos hq _).le).trans_eq _)
  unfold goldbachBrunFifthConstant
  ring

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_short_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ)+1 ≤ η*n := by
  have gp := gap_pos
  obtain ⟨b,hb⟩ := exists_nat_gt (48/η)
  filter_upwards [compactBrun_clog_budget,compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b),eventually_ge_atTop b] with n hn hb' hnb
  let u := Nat.clog 2 n
  let L := (24*u)*(n/u^3)
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  have hb2 : (b:ℝ) ≤ (u:ℝ)^2 := by
    exact_mod_cast (show b ≤ u^2 from hb'.trans (le_self_pow₀ hu (by decide)))
  have h1 := (div_lt_iff₀ hη).mp (hb.trans_le hb2)
  have h2 := (div_lt_iff₀ hη).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have h0 : u^2 * L ≤ 24*n := by
    calc
      _ = 24*((n/u^3)*u^3) := by dsimp only [L]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hc : (u:ℝ)^2 * L ≤ 24*(n:ℝ) := by exact_mod_cast h0
  have hh : 48*(L:ℝ) ≤ 24*((n:ℝ)*η) := by
    calc
      _ ≤ ((u:ℝ)^2*η)*L := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = (u:ℝ)^2*L*η := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hη.le).trans (le_of_eq (by ring))
  change (L:ℝ)+1 ≤ η*n
  linarith

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_uniform [CharP K 2] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactBrunFifth (n-gapN) p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-gapN)|) < ε := by
  have gp := gap_pos
  have ht := (compactBrun_clog_div 32).const_mul (26*goldbachBrunFifthConstant)
  rw [mul_zero] at ht
  filter_upwards [compactBrun_clog_budget, eventually_ge_atTop (2*gapN),
    eventually_ge_atTop ⌈(gapN:ℝ)/δ⌉₊,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/20:ℝ)),
    ht.eventually (gt_mem_nhds hε)] with n hn hn2 dn hδn htw hlim
  intro h hm hd S hS
  obtain ⟨hn,hu,ht',hy⟩ := hn
  let u := Nat.clog 2 n
  let z := n/u^3
  let L := (24*u)*z
  let f (p : ℕ × ℕ) := compactBrunFifth (n-gapN) p.1 p.2 u (30*u^4) z h / (qK K:ℝ)^(n-gapN)
  have hu' : 1 ≤ u := by omega
  have hz : 30*u^4 ≤ z := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < u^3)).mpr
    rwa [mul_assoc, ← pow_add]
  have hk : 10*(2*L) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(2*(L:ℝ)) ≤ n by
      change (L:ℝ)+1 ≤ (1/20:ℝ)*n at htw
      linarith)
  have hcast : ((n-gapN:ℕ):ℝ)+gapN = n := by rw [Nat.cast_sub (show gapN≤n by omega)]; ring
  have deg : (gapN:ℝ) ≤ n * δ := (div_le_iff₀ hδ).mp (Nat.ceil_le.mp dn)
  have hw (p : ℕ × ℕ) (hp : p ∈ S) := (mem_filter.mp (hS hp)).2
  have hd₀ (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ n := by
    exact (Nat.le_of_lt (mem_range.mp (mem_product.mp (mem_filter.mp (hS hp)).1).1))
  have hb (p : ℕ × ℕ) (hp : p ∈ S) : p.1+p.2+2*L ≤ n-gapN := by
    obtain ⟨_,_,hi,hj,_,_⟩ := hw p hp
    change (L:ℝ)+1 ≤ δ/4*n at hδn
    exact_mod_cast (show (p.1:ℝ)+p.2+2*(L:ℝ) ≤ ((n-gapN:ℕ):ℝ) by
      linarith only [hi,hj,hcast,deg,hδn,mul_nonneg hδ.le
        (Nat.cast_nonneg (α:=ℝ) (n-gapN)),mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
  have ha := compactBrun_seam_sum S hn hu' (fun p hp =>
    ⟨hd₀ p hp,(hw p hp).2.2.2.2⟩) f (C:=goldbachBrunFifthConstant)
    (by unfold goldbachBrunFifthConstant; positivity) (fun p hp => by
      obtain ⟨hi,hj,_,_,_,_⟩ := hw p hp
      exact goldbach_brun_fifth_rate hm.ne_zero hd hn2 hu' ht' hi hj hz
        (by change 2*L ≤ p.1; omega) (by change 2*L ≤ p.2; omega) (hb p hp))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) ?_
  apply lt_of_eq_of_lt _ hlim
  have hn' : (0:ℝ) < n := by positivity
  dsimp only [u]
  field_simp

end
end SuperPolyChar2.Gap


/- Source Part64BrunExceptional -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunExceptionalfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_image_le (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (f : K[X] → ℝ) (hf : ∀ F, 0 ≤ f F) :
    (∑ F : MonicDegK K (n-gapN), f (F.val+H)) ≤ ∑ G : MonicDegK K n, f G.val := by
  have gp := gap_pos
  let φ (F : MonicDegK K (n-gapN)) : MonicDegK K n :=
    ⟨F.val+H,brun_short_complement hn hm hH F⟩
  have hi : Function.Injective φ := by
    intro F G he
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  exact sum_le_sum_of_injOn φ hi.injOn (fun _ _ => mem_univ _)
    (fun _ _ => le_rfl) (fun F _ _ => hf F.val)

set_option maxHeartbeats 4000000 in
private theorem gb_brun_cross_cs {ι : Type*} (T : Finset ι)
    (a b : ι → ℝ) {A B C : ℝ} (hC : 0 ≤ C)
    (ha : (∑ i ∈ T, a i ^ 2) ≤ A) (hb : (∑ i ∈ T, b i ^ 2) ≤ B)
    (hw : A*B = C^2) :
    (∑ i ∈ T, a i*b i) ≤ C := by
  have gp := gap_pos
  have ha' : 0 ≤ A := (sum_nonneg fun _ _ => sq_nonneg _).trans ha
  have hb' : 0 ≤ ∑ i ∈ T, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc := (Finset.sum_mul_sq_le_sq_mul_sq T a b).trans
    ((mul_le_mul ha hb hb' ha').trans_eq hw)
  have h := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hC] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_bad_cross (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) :
    (∑ F : MonicDegK K (n-gapN), if compactBrunGood I F.val ∧ compactBrunGood I (F.val+H)
      then 0 else compactBrunTau F.val * compactBrunTau (F.val+H)) ≤
      6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2) := by
  have gp := gap_pos
  let a (F : K[X]) : ℝ := if compactBrunGood I F then 0 else compactBrunTau F
  let b (F : K[X]) : ℝ := compactBrunTau F
  let M : ℝ := ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n
  let W : ℝ := ∑ P ∈ I,(compactBrunNorm P)^2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ M := by positivity
  have hq : (1:ℝ) ≤ qK K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have he (k : ℕ) (hk : k ≤ n) : ((k+1:ℕ):ℝ)^3 * (qK K:ℝ)^k ≤ M := by
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk) _)
      (pow_le_pow_right₀ hq hk) (by positivity) (by positivity)
  have hA (k : ℕ) (hk : k ≤ n) : (∑ F : MonicDegK K k, (a F.val)^2) ≤ 9*M*W := by
    have hh := compactBrun_bad_second_moment k hI
    refine (le_of_eq (sum_congr rfl ?_)).trans (hh.trans ?_)
    · intro F _
      unfold a
      split_ifs <;> simp
    · rw [mul_assoc 9]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he k hk) (by norm_num)) hW
  have hB (k : ℕ) (hk : k ≤ n) : (∑ F : MonicDegK K k,(b F.val)^2) ≤ M :=
    (Part48e.divisor_second_moment k).trans (he k hk)
  have hAa := (gb_brun_image_le hn hm hH (fun F => (a F)^2) (fun _ => sq_nonneg _)).trans (hA n le_rfl)
  have hBb := (gb_brun_image_le hn hm hH (fun F => (b F)^2) (fun _ => sq_nonneg _)).trans (hB n le_rfl)
  have hleft := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-gapN)))
    (fun F => a F.val) (fun F => b (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hA _ (by omega)) hBb (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  have hright := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-gapN)))
    (fun F => b F.val) (fun F => a (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hB _ (by omega)) hAa (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  calc
    _ ≤ ∑ F : MonicDegK K (n-gapN), (a F.val * b (F.val+H) + b F.val * a (F.val+H)) := by
      apply sum_le_sum
      intro F _
      by_cases hF : compactBrunGood I F.val <;> by_cases hG : compactBrunGood I (F.val+H)
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp [a,b,hF,hG]
      · simp only [a,b,hF,hG,false_and,ite_false]
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hleft hright).trans_eq (by unfold M W; ring)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_restoration_le (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (R z i j : ℕ) :
    |∑ F : MonicDegK K (n-gapN), if IsCoprime H F.val then
      compactBrunCorrection I R z i j F.val (F.val+H) else 0| ≤
    (((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4) *
      (6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)) := by
  have gp := gap_pos
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  have hC : 0 ≤ C := by positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (goldbach_brun_bad_cross hn hm hH hI) hC)
  rw [mul_sum]
  apply sum_le_sum
  intro F _
  have hF := F.property
  have hG := brun_short_complement hn hm hH F
  have ht := compactBrunCorrection_abs_le (R := R) (z := z) (i := i) (j := j)
    hI hF.1 hG.1 ((le_of_eq hF.2).trans (Nat.sub_le n gapN)) hG.2.le
  by_cases hc : IsCoprime H F.val
  · rw [ite_eq_left hc]
    simpa only [mul_ite,mul_zero,C] using ht
  · rw [ite_eq_right hc,abs_zero]
    exact mul_nonneg hC (by split_ifs <;> positivity)

set_option maxHeartbeats 4000000 in
theorem gb_brun_restoration_scaled [CharP K 2] {n u i j : ℕ} {h : K[X]}
    (hm : h.Monic) (hd : h.natDegree=n) (hn : 1 ≤ n) (hu : 22 ≤ u) (hn2 : n ≤ 2^u) (hbudget : 30*u^7 ≤ n) :
    ((n+1:ℕ):ℝ)^4 * |∑ F : MonicDegK K (n-gapN), if IsCoprime h F.val then
      compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
        i j F.val (F.val+h) else 0| / (qK K:ℝ)^n ≤ 36 / (2:ℝ)^u := by
  have gp := gap_pos
  let R := 24*u
  let z := n/u^3
  let I := compactBrunBand K (30*u^4) z
  let N : ℝ := ((n+1:ℕ):ℝ)
  let Q : ℝ := (qK K:ℝ)^n
  let C := ((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4
  let S := Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)
  have hz : z ≤ n := Nat.div_le_self ..
  have hR : R ≤ n := by
    have hu' : u ≤ u^7 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    dsimp only [R]
    omega
  have hN : (1:ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hQ : 0 < Q := by dsimp [Q]; exact pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hC : 0 ≤ C := by positivity
  have hRt : ((R*z+1:ℕ):ℝ) ≤ N^2 := by
    dsimp [N]
    exact_mod_cast (show R*z+1 ≤ (n+1)^2 from by
      have h1 := Nat.mul_le_mul hR hz
      nlinarith)
  have hEnv : compactBrunEnvelope n R ≤ N^(R+1) := by
    unfold compactBrunEnvelope N
    push_cast
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hR) (by positivity)
  have hone : 1 ≤ N^2 := one_le_pow₀ hN
  have hEnv0 : 0 ≤ compactBrunEnvelope n R := by unfold compactBrunEnvelope; positivity
  have hC' : C ≤ 6*N^2*(N^(R+1))^4 := by
    apply mul_le_mul (by linarith) (pow_le_pow_left₀ hEnv0 hEnv _)
      (by positivity) (by positivity)
  have hS : S ≤ N / (2:ℝ)^(15*u^4) := compactBrunBand_sqrt_mass hn hz
  have hI (P : K[X]) (hP : P ∈ I) : P.Monic ∧ Irreducible P :=
    ⟨(mem_compactBrunBand.mp hP).1,(mem_compactBrunBand.mp hP).2.1⟩
  have herr := goldbach_brun_restoration_le hn hm hd hI R z i j
  let t := 4+2+(R+1)*4+3+1
  have hN2 : N ≤ (2:ℝ)^(u+1) := by
    dsimp [N]
    have hlt : n+1 ≤ 2^(u+1) := by
      rw [pow_succ]
      have hp : 0 < 2^u := by positivity
      omega
    exact_mod_cast hlt
  have ht : t ≤ 110*u := by dsimp [t,R]; omega
  have ht' : (u+1)*t+u ≤ 15*u^4 := by
    have hu2 : 16 ≤ u^2 := Nat.pow_le_pow_left (by omega : 4 ≤ u) 2
    have hlin : u ≤ u^2 := le_self_pow₀ (by omega : 1 ≤ u) (by decide)
    have hU : (u+1)*t ≤ 220*u^2 := by
      exact (Nat.mul_le_mul (by omega : u+1 ≤ 2*u) ht).trans_eq (by ring)
    calc
      _ ≤ 221*u^2 := by omega
      _ ≤ (15*u^2)*u^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (N^4 * (C * (6*N^3*Q*S))) / Q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left herr (by positivity)) hQ.le
    _ = N^4 * C * (6*N^3*S) := by field_simp
    _ ≤ N^4 * (6*N^2*(N^(R+1))^4) * (6*N^3*(N/(2:ℝ)^(15*u^4))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC' (by positivity))
        (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity) (by positivity)
    _ = 36 * N^t / (2:ℝ)^(15*u^4) := by
      unfold t
      simp only [pow_add,pow_mul,pow_one]
      ring
    _ ≤ 36 * ((2:ℝ)^(u+1))^t / (2:ℝ)^(15*u^4) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN2 _) (by norm_num)) (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp only [← pow_mul,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht') (by norm_num)

set_option maxHeartbeats 4000000 in
private theorem gb_brun_restoration_uniform_large_denominator [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : K[X], h.Monic → h.natDegree=n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n|) < ε := by
  have gp := gap_pos
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp compactBrun_clog_atTop
  have ht' := ht.const_mul 36
  rw [mul_zero] at ht'
  filter_upwards [compactBrun_clog_budget, ht'.eventually (gt_mem_nhds hε)] with n H hsmall
  intro h hm hd T hT
  obtain ⟨hn,hu,hn2,hbud⟩ := H
  let u := Nat.clog 2 n
  let N := ((n+1:ℕ):ℝ)
  let q := (qK K:ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 < q := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hsmall' : 36 / (2:ℝ)^u < ε := by simpa only [Function.comp_apply, one_div_pow,mul_one_div] using hsmall
  have hcard : (T.card:ℝ) ≤ N^2 := by
    dsimp only [N]
    exact_mod_cast (show T.card ≤ (n+1)^2 from (card_le_card hT).trans_eq (by simp [pow_two]))
  have hpoint (p : ℕ × ℕ) :
      |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q| ≤
        36 / ((2:ℝ)^u*N^4) := by
    have hs := gb_brun_restoration_scaled (i := p.1) (j := p.2) hm hd hn hu hn2 hbud
    rw [abs_div,abs_of_pos hq]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2:ℝ)^u * (N^4 * |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h| / q) := by ring
      _ ≤ (2:ℝ)^u * (36 / (2:ℝ)^u) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 36 := by field_simp
  have hsum : (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q|) ≤
      N^2 * (36 / ((2:ℝ)^u*N^4)) := by
    calc
      _ ≤ ∑ _ ∈ T, 36 / ((2:ℝ)^u*N^4) := sum_le_sum fun p _ => hpoint p
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnle : (n:ℝ)^2 ≤ N^2 := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    exact_mod_cast Nat.le_succ n
  calc
    _ ≤ N^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h / q|) :=
      mul_le_mul_of_nonneg_right hnle (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ N^2 * (N^2 * (36 / ((2:ℝ)^u*N^4))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 36 / (2:ℝ)^u := by field_simp
    _ < ε := hsmall'

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_restoration_uniform [CharP K 2] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h.Monic → h.natDegree=n →
      ∀ T ⊆ ((range (n+1)) ×ˢ (range (n+1))),
        (n:ℝ)^2 * (∑ p ∈ T, |goldbachBrunRestoration n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^(n-gapN)|) < ε := by
  have gp := gap_pos
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_ge_atTop gapN,
    gb_brun_restoration_uniform_large_denominator (K:=K) (div_pos hε (pow_pos hq gapN))] with n hn hf
  intro h hm hd T hT
  let u := Nat.clog 2 n
  let f (p : ℕ × ℕ) := goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h
  have ha := hf h hm hd T hT
  rw [lt_div_iff₀ (pow_pos hq gapN)] at ha
  change (n:ℝ)^2 * ∑ p ∈ T, |f p / (qK K:ℝ)^(n-gapN)| < ε
  have he (p : ℕ × ℕ) :
      |f p / (qK K:ℝ)^(n-gapN)| = |f p / (qK K:ℝ)^n| * (qK K:ℝ)^gapN := by
    rw [abs_div,abs_div,abs_of_pos (pow_pos hq _),abs_of_pos (pow_pos hq _)]
    have eqn : (qK K:ℝ)^n = (qK K:ℝ)^(n-gapN)*(qK K:ℝ)^gapN := by
      rw [← pow_add,Nat.sub_add_cancel hn]
    rw [eqn]
    field_simp
  simp only [he,← sum_mul,← mul_assoc] at *
  exact ha

end
end SuperPolyChar2.Gap


/- Source Part64BrunSmooth -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunSmoothfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  have gp := gap_pos
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem goldbach_cofactor_expansion (n : ℕ) (H : K[X]) (a b : ℕ → ℝ) :
    goldbachGatedBracket n H (movingSmoothCofactor (n-gapN) a) (movingSmoothCofactor n b) =
      ∑ d ∈ range (n-gapN+1), ∑ e ∈ range (n+1), a d*b e*goldbachCofactorCell n H d e := by
  have gp := gap_pos
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket movingSmoothCofactor
  simp only [sum_mul,mul_sum,goldbach_brun_ite_sum]
  rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-gapN)))) (t:=range (n+1))]
  simp_rw [sum_comm (s:=(univ : Finset (MonicDegK K (n-gapN)))) (t:=range (n-gapN+1))]
  rw [sum_comm (s:=range (n+1)) (t:=range (n-gapN+1))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val
  · simp only [h,ite_true]
    ring
  · simp [h]

set_option maxHeartbeats 4000000 in
def goldbachSmoothCofactorBox (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  goldbachGatedBracket n H (movingSmoothCofactor (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
    (movingSmoothCofactor n (s86SmoothDegreeWeight x n))

set_option maxHeartbeats 4000000 in
def GoldbachSignedBoxLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H → |goldbachSmoothCofactorBox x n H| / scale n H < ε

set_option maxHeartbeats 4000000 in
theorem goldbach_smooth_cofactor_cells (x : ℝ) (n : ℕ) (H : K[X]) :
    goldbachSmoothCofactorBox x n H =
      ∑ d ∈ range (n-gapN+1), ∑ e ∈ range (n+1),
        s86SmoothDegreeWeight x (n-gapN) d * s86SmoothDegreeWeight x n e *
          goldbachCofactorCell n H d e :=
  goldbach_cofactor_expansion n H _ _

set_option maxHeartbeats 4000000 in
def goldbachActiveBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ)

set_option maxHeartbeats 4000000 in
def goldbachBoxOne (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n).filter fun p => p.2 + 6*(Nat.clog 2 n)^4 ≤ p.1

set_option maxHeartbeats 4000000 in
def goldbachBoxTwo (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n).filter fun p => p.1 + 6*(Nat.clog 2 n)^4 ≤ p.2

set_option maxHeartbeats 4000000 in
def goldbachBoxMiddle (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (goldbachActiveBox δ n \ goldbachBoxOne δ n) \ goldbachBoxTwo δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxThin (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n ∩ goldbachThinSeam δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxLow (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  goldbachBoxMiddle δ n \ goldbachThinSeam δ n

set_option maxHeartbeats 4000000 in
def goldbachBoxPiece [CharP K 2] (x : ℝ) (n : ℕ) (H : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x (n-gapN) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2) / scale n H

set_option maxHeartbeats 4000000 in
theorem goldbach_boxOne_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxOne δ n) :
    (p.1:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ) ∧ p.2+6*(Nat.clog 2 n)^4 ≤ p.1 :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_boxTwo_mem {δ : ℝ} {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ goldbachBoxTwo δ n) :
    (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧ p.1+6*(Nat.clog 2 n)^4 ≤ p.2 :=
  ⟨(mem_filter.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.2,(mem_filter.mp hp).2⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_boxLow_mem {δ : ℝ} {n : ℕ} (hn : 600*(Nat.clog 2 n)^4 ≤ n)
    {p : ℕ × ℕ} (hp : p ∈ goldbachBoxLow δ n) : 100*p.1 ≤ 11*n ∧ 100*p.2 ≤ 11*n := by
  have gp := gap_pos
  obtain ⟨hmid,hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hrem,hout₂⟩ := Finset.mem_sdiff.mp hmid
  obtain ⟨hb,hout₁⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx,ha,hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < p.2+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₁ (mem_filter.mpr ⟨hb,h⟩)
  have hright : p.2 < p.1+6*(Nat.clog 2 n)^4 :=
    lt_of_not_ge fun h => hout₂ (mem_filter.mpr ⟨hrem,h⟩)
  have hlow : 10*p.1 < n ∨ 10*p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx,hc.1,hc.2,ha,hb',hleft.le,hright.le⟩)
  omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_width_eventually :
    ∀ᶠ n : ℕ in atTop, 600*(Nat.clog 2 n)^4 ≤ n := by
  have gp := gap_pos
  filter_upwards [eventually_ge_atTop 1,
    (compactBrun_clog_div 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/600))] with n hn h
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h
  exact_mod_cast (show (600:ℝ)*(Nat.clog 2 n:ℝ)^4 ≤ n by linarith)

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_vanish {x : ℝ} {m i : ℕ} (hx : 0 < x) (hm : 0 < m)
    (hi : ¬(i:ℝ) ≤ (1/2-1/x)*(m:ℝ)) : s86SmoothDegreeWeight x m i = 0 := by
  have gp := gap_pos
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1/2-1/x < (i:ℝ)/m :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

set_option maxHeartbeats 4000000 in
theorem goldbach_box_split [CharP K 2] {x : ℝ} {n : ℕ} (hx : 0 < x)
    (hn : 2*gapN ≤ n) (H : K[X]) :
    goldbachSmoothCofactorBox x n H / scale n H =
      goldbachBoxPiece x n H (goldbachBoxOne (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxTwo (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxThin (1/x) n) +
      goldbachBoxPiece x n H (goldbachBoxLow (1/x) n) := by
  have gp := gap_pos
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x (n-gapN) p.1 *
    s86SmoothDegreeWeight x n p.2 * goldbachCofactorCell n H p.1 p.2
  let B := goldbachActiveBox (1/x) n
  let A₁ := goldbachBoxOne (1/x) n
  let A₂ := goldbachBoxTwo (1/x) n
  let M := goldbachBoxMiddle (1/x) n
  let T := goldbachThinSeam (1/x) n
  have hcut : (∑ p ∈ (range n) ×ˢ (range (n+1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1:ℝ) ≤ (1/2-1/x)*((n-gapN:ℕ):ℝ)
    · have hj : ¬(p.2:ℝ) ≤ (1/2-1/x)*(n:ℝ) := fun hj => hout (mem_filter.mpr ⟨hp,hi,hj⟩)
      simp only [f,goldbach_brun_vanish hx (show 0 < n by omega) hj,mul_zero,zero_mul]
    · simp only [f,goldbach_brun_vanish hx (show 0 < n-gapN by omega) hi,zero_mul]
  have h₁ : A₁ ⊆ B := filter_subset _ _
  have h₂ : A₂ ⊆ B \ A₁ := filter_subset _ _
  have hT : M ∩ T ⊆ M := inter_subset_left
  have hM : M \ (M ∩ T) = M \ T := by ext p; simp only [Finset.mem_sdiff,mem_inter]; tauto
  have h₁' := sum_sdiff (f:=f) h₁
  have h₂' := sum_sdiff (f:=f) h₂
  have hT' := sum_sdiff (f:=f) hT
  change (∑ p ∈ M, f p) + ∑ p ∈ A₂, f p = ∑ p ∈ B \ A₁, f p at h₂'
  rw [hM] at hT'
  rw [goldbach_smooth_cofactor_cells]
  have extend : (∑ d ∈ range (n-gapN+1), ∑ e ∈ range (n+1), f (d,e)) =
      ∑ d ∈ range n, ∑ e ∈ range (n+1), f (d,e) := by
    refine sum_subset (range_subset_range.mpr (by omega)) ?_
    intro i hi ho
    apply sum_eq_zero
    intro j _
    have hk : (1/2-1/x)*((n-gapN:ℕ):ℝ) < i := by
      have a : ((n-gapN:ℕ):ℝ) < i := by
        exact_mod_cast (show n-gapN < i by simp only [mem_range] at ho; omega)
      have b : 0 ≤ 1/x := by positivity
      nlinarith only [a,b,Nat.cast_nonneg (α:=ℝ) (n-gapN)]
    simp only [f,goldbach_brun_vanish hx (show 0 < n-gapN by omega) (not_le.mpr hk),zero_mul]
  change (∑ d ∈ range (n-gapN+1), ∑ e ∈ range (n+1), f (d,e)) / scale n H = _
  rw [extend]
  unfold goldbachBoxPiece
  rw [← add_div,← add_div,← add_div]
  apply congrArg (fun a => a / scale n H)
  change (∑ d ∈ range n, ∑ e ∈ range (n+1), f (d,e)) =
    (∑ p ∈ A₁,f p)+(∑ p ∈ A₂,f p)+(∑ p ∈ M ∩ T,f p)+(∑ p ∈ M \ T,f p)
  rw [← sum_product, hcut]
  linarith only [h₁',h₂',hT']

set_option maxHeartbeats 4000000 in
private theorem brun_scale_pos [CharP K 2] {n : ℕ} {H : K[X]} (hH : Admissible n H) :
    0 < scale n H := by
  have gp := gap_pos
  unfold scale
  have hS := movingSingular_ge_ninth hH.2.2
  exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) (by linarith)

set_option maxHeartbeats 4000000 in
theorem goldbach_box_piece_le [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hH : Admissible n H) (S : Finset (ℕ × ℕ)) :
    |goldbachBoxPiece x n H S| ≤
      9*((n:ℝ)^2 * ∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-gapN)|) := by
  have gp := gap_pos
  have hl := movingSingular_ge_ninth hH.2.2
  have hp : 0 < movingSingular H := by linarith
  let f (p : ℕ × ℕ) := goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-gapN)
  let w := s86SmoothDegreeWeight x (n-gapN)
  let v := s86SmoothDegreeWeight x n
  rw [goldbachBoxPiece,scale,← div_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * v p.2 * f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |f p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x (n-gapN) d).trans (by
          have hN : ((n-gapN:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n gapN
          linarith only [hN,Nat.cast_nonneg (α:=ℝ) n])
      have hv (d : ℕ) : v d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have hw0 := s94_smooth_weight_nonneg x (n-gapN) p.1
      have hv0 := s94_smooth_weight_nonneg x n p.2
      rw [abs_mul,abs_of_nonneg (mul_nonneg hw0 hv0),sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hv _) hv0 (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |f p| := (mul_sum ..).symm
    _ ≤ _ := by
      have h0 : (1:ℝ) ≤ 9*movingSingular H := by linarith
      have h1 : 0 ≤ (n:ℝ)^2 * ∑ p ∈ S, |f p| :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right h0 h1]

set_option maxHeartbeats 4000000 in
theorem goldbach_box_piece_power [CharP K 2] (x : ℝ) {n : ℕ} {H : K[X]}
    (hn : 1 ≤ n) (hH : Admissible n H) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ range n ×ˢ range (n+1))
    (hp : ∀ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^5 ≤ 1) :
    |goldbachBoxPiece x n H S| ≤ 18/(n:ℝ) := by
  have gp := gap_pos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hC : (S.card:ℝ) ≤ 2*(n:ℝ)^2 := by
    have hc : S.card ≤ n*(n+1) := (card_le_card hS).trans_eq (by simp)
    have hc' : (S.card:ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast hc
    exact hc'.trans (by nlinarith)
  refine (goldbach_box_piece_le x hH S).trans ?_
  have h : (∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-gapN)|) ≤
      2*(n:ℝ)^2/(n:ℝ)^5 := by
    apply (le_div_iff₀ (pow_pos hn0 _)).mpr
    rw [sum_mul]
    exact (sum_le_sum (fun p hp' => hp p hp')).trans (by simpa using hC)
  calc
    _ ≤ 9*((n:ℝ)^2*(2*(n:ℝ)^2/(n:ℝ)^5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
    _ = _ := by field_simp; norm_num

end
end SuperPolyChar2.Gap
