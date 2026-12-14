import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series58
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series59
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series63
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series65

-- Adapted for this bundle from SuperPolyChar2.Part64BrunFifth. See entry for licenses and changes.
section Part64BrunFifth
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite66x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_fifth_inner [CharP K 2] {D M h : K[X]} {n u y z : ℕ}
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M) (hu : IsCoprime (D*M) h)
    (hh : h ≠ 0) (hsize : D.natDegree+M.natDegree+h.natDegree ≤ qK K ^ y)
    (hn : 1 ≤ n) (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hzn : z ≤ n)
    (budget : D.natDegree + M.natDegree + 2*((24*u)*z) ≤ n) :
    |compactBrunFifthInner n u y z D M h| ≤
      (qK K:ℝ)^(n - (D.natDegree + M.natDegree)) * compactBrunInnerFactor y z n := by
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_le [CharP K 2] {h : K[X]} {n i j u y z : ℕ}
    (hh : h ≠ 0) (hsize : i+j+h.natDegree ≤ qK K ^ y)
    (ht : n ≤ 2^u) (hy : 1 ≤ y) (hz : y ≤ z) (hi : z ≤ i) (hj : z ≤ j)
    (hbi : 2*((24*u)*z) ≤ i) (hbj : 2*((24*u)*z) ≤ j)
    (budget : i+j+2*((24*u)*z) ≤ n) :
    |compactBrunFifth n i j u y z h| ≤
      (qK K:ℝ)^n * (compactBrunOuterFactor y z i * compactBrunOuterFactor y z j *
        compactBrunInnerFactor y z n) := by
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_ratio {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((30*u^4:ℕ):ℝ) / ((n/u^3+1:ℕ):ℝ) ≤ 30 * (u:ℝ)^7 / n := by
  have hd : (n:ℝ) ≤ (u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ n (by positivity : 0 < u^3)).le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn']
  calc
    _ ≤ ((30*u^4:ℕ):ℝ) * ((u:ℝ)^3 * ((n/u^3+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by push_cast; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_outer_rate {n i u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hi : n ≤ 10*i) :
    compactBrunOuterFactor (30*u^4) (n/u^3) i ≤
      (30 * Real.exp 4 + 20 * Real.exp 33) * (u:ℝ)^7 / n := by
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_inner_rate {n u : ℕ} (hn : 2 ≤ n) (hu : 1 ≤ u) :
    compactBrunInnerFactor (30*u^4) (n/u^3) (n-1) ≤
      (900 * Real.exp 9 + 8 * Real.exp 33) * (u:ℝ)^14 / (n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by omega)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  let N := n-1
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def goldbachBrunFifthConstant : ℝ :=
  (30*Real.exp 4 + 20*Real.exp 33)^2 * (900*Real.exp 9 + 8*Real.exp 33)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_rate [CharP K 2] {H : K[X]} {n d e u : ℕ}
    (hh : H ≠ 0) (hH : H.natDegree=n)
    (hn : 2 ≤ n) (hu : 1 ≤ u) (ht : n ≤ 2^u)
    (hi : n ≤ 10*d) (hj : n ≤ 10*e)
    (hz : 30*u^4 ≤ n/u^3)
    (hbi : 2*((24*u)*(n/u^3)) ≤ d) (hbj : 2*((24*u)*(n/u^3)) ≤ e)
    (budget : d+e+2*((24*u)*(n/u^3)) ≤ n-1) :
    |compactBrunFifth (n-1) d e u (30*u^4) (n/u^3) H / (qK K:ℝ)^(n-1)| ≤
      goldbachBrunFifthConstant*(u:ℝ)^28/(n:ℝ)^4 := by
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
  have hw := goldbach_brun_fifth_le hh hs (show n-1 ≤ 2^u by omega)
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_short_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ)+1 ≤ η*n := by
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_fifth_uniform [CharP K 2] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactBrunFifth (n-1) p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-1)|) < ε := by
  have ht := (compactBrun_clog_div 32).const_mul (26*goldbachBrunFifthConstant)
  rw [mul_zero] at ht
  filter_upwards [compactBrun_clog_budget, eventually_ge_atTop 2,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/20:ℝ)),
    ht.eventually (gt_mem_nhds hε)] with n hn hn2 hδn htw hlim
  intro h hm hd S hS
  obtain ⟨hn,hu,ht',hy⟩ := hn
  let u := Nat.clog 2 n
  let z := n/u^3
  let L := (24*u)*z
  let f (p : ℕ × ℕ) := compactBrunFifth (n-1) p.1 p.2 u (30*u^4) z h / (qK K:ℝ)^(n-1)
  have hu' : 1 ≤ u := by omega
  have hz : 30*u^4 ≤ z := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < u^3)).mpr
    rwa [mul_assoc, ← pow_add]
  have hk : 10*(2*L) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(2*(L:ℝ)) ≤ n by
      change (L:ℝ)+1 ≤ (1/20:ℝ)*n at htw
      linarith)
  have hcast : ((n-1:ℕ):ℝ)+1 = n := by rw [Nat.cast_sub hn]; push_cast; ring
  have hw (p : ℕ × ℕ) (hp : p ∈ S) := (mem_filter.mp (hS hp)).2
  have hd₀ (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ≤ n := by
    exact (Nat.le_of_lt (mem_range.mp (mem_product.mp (mem_filter.mp (hS hp)).1).1))
  have hb (p : ℕ × ℕ) (hp : p ∈ S) : p.1+p.2+2*L ≤ n-1 := by
    obtain ⟨_,_,hi,hj,_,_⟩ := hw p hp
    change (L:ℝ)+1 ≤ δ/4*n at hδn
    exact_mod_cast (show (p.1:ℝ)+p.2+2*(L:ℝ) ≤ ((n-1:ℕ):ℝ) by
      linarith only [hi,hj,hcast,hδn,mul_nonneg hδ.le
        (Nat.cast_nonneg (α:=ℝ) (n-1)),mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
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
end SuperPolyChar2.Part64

end Part64BrunFifth

-- Adapted for this bundle from SuperPolyChar2.Part64BrunExceptional. See entry for licenses and changes.
section Part64BrunExceptional
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite66x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_image_le (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (f : K[X] → ℝ) (hf : ∀ F, 0 ≤ f F) :
    (∑ F : MonicDegK K (n-1), f (F.val+H)) ≤ ∑ G : MonicDegK K n, f G.val := by
  let φ (F : MonicDegK K (n-1)) : MonicDegK K n :=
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
    (∑ F : MonicDegK K (n-1), if compactBrunGood I F.val ∧ compactBrunGood I (F.val+H)
      then 0 else compactBrunTau F.val * compactBrunTau (F.val+H)) ≤
      6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2) := by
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
  have hleft := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-1)))
    (fun F => a F.val) (fun F => b (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hA _ (by omega)) hBb (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  have hright := gb_brun_cross_cs (univ : Finset (MonicDegK K (n-1)))
    (fun F => b F.val) (fun F => a (F.val+H))
    (C:=3*M*Real.sqrt W) (by positivity) (hB _ (by omega)) hAa (by
      rw [mul_pow,Real.sq_sqrt hW]; ring)
  calc
    _ ≤ ∑ F : MonicDegK K (n-1), (a F.val * b (F.val+H) + b F.val * a (F.val+H)) := by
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
    |∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
      compactBrunCorrection I R z i j F.val (F.val+H) else 0| ≤
    (((4:ℝ)*((R*z+1:ℕ):ℝ)+2) * (compactBrunEnvelope n R)^4) *
      (6 * ((n+1:ℕ):ℝ)^3 * (qK K:ℝ)^n * Real.sqrt (∑ P ∈ I,(compactBrunNorm P)^2)) := by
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
    hI hF.1 hG.1 ((le_of_eq hF.2).trans (Nat.sub_le n 1)) hG.2.le
  by_cases hc : IsCoprime H F.val
  · rw [ite_eq_left hc]
    simpa only [mul_ite,mul_zero,C] using ht
  · rw [ite_eq_right hc,abs_zero]
    exact mul_nonneg hC (by split_ifs <;> positivity)

set_option maxHeartbeats 4000000 in
theorem gb_brun_restoration_scaled [CharP K 2] {n u i j : ℕ} {h : K[X]}
    (hm : h.Monic) (hd : h.natDegree=n) (hn : 1 ≤ n) (hu : 22 ≤ u) (hn2 : n ≤ 2^u) (hbudget : 30*u^7 ≤ n) :
    ((n+1:ℕ):ℝ)^4 * |∑ F : MonicDegK K (n-1), if IsCoprime h F.val then
      compactBrunCorrection (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3)
        i j F.val (F.val+h) else 0| / (qK K:ℝ)^n ≤ 36 / (2:ℝ)^u := by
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
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^(n-1)|) < ε := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_ge_atTop 1,
    gb_brun_restoration_uniform_large_denominator (K:=K) (div_pos hε hq)] with n hn hf
  intro h hm hd T hT
  let u := Nat.clog 2 n
  let f (p : ℕ × ℕ) := goldbachBrunRestoration n p.1 p.2 u (30*u^4) (n/u^3) h
  have ha := hf h hm hd T hT
  rw [lt_div_iff₀ hq] at ha
  change (n:ℝ)^2 * ∑ p ∈ T, |f p / (qK K:ℝ)^(n-1)| < ε
  have he (p : ℕ × ℕ) :
      |f p / (qK K:ℝ)^(n-1)| = |f p / (qK K:ℝ)^n| * (qK K:ℝ) := by
    rw [abs_div,abs_div,abs_of_pos (pow_pos hq _),abs_of_pos (pow_pos hq _)]
    have eqn : (qK K:ℝ)^n = (qK K:ℝ)^(n-1)*(qK K:ℝ) := by
      rw [← pow_succ,Nat.sub_add_cancel hn]
    rw [eqn]
    field_simp
  simp only [he,← sum_mul,← mul_assoc] at *
  exact ha

end
end SuperPolyChar2.Part64

end Part64BrunExceptional

-- Adapted for this bundle from SuperPolyChar2.Part64BrunLowBridge. See entry for licenses and changes.
section Part64BrunLowBridge
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part34
open scoped Classical BigOperators Topology
noncomputable section
noncomputable local instance localFinite66x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e a : ℕ} {D M H : K[X]}

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_low_offset {V : K[X]} {j : ℕ} (hD : D.Monic)
    (hV : V.degree < (j:WithBot ℕ)) :
    (D*V).degree < ((D.natDegree+j:ℕ):WithBot ℕ) := by
  by_cases h0 : V=0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hV
    have ht : V.natDegree < j := by exact_mod_cast hV
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero h0),natDegree_mul hD.ne_zero h0]
    exact_mod_cast (by omega : D.natDegree+V.natDegree < D.natDegree+j)

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem goldbach_low_CRT_lift
    (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D M)
    (hn : D.natDegree+M.natDegree+a+1=n)
    (hh : IsMonicOfDegree H n) (g : K[X] → K[X] → ℝ) :
    (∑ F ∈ compactCRTLayer (n-1) D M H, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a =
      𝔼 Z : MonicDegK K a,
        g ((compactAxisLift D H M).1+M*Z.val) (D*Z.val+(compactAxisLift D H M).2) := by
  let A := (compactAxisLift D H M).1
  let B := (compactAxisLift D H M).2
  have hDe : IsMonicOfDegree D D.natDegree := ⟨rfl,hD⟩
  have hMe : IsMonicOfDegree M M.natDegree := ⟨rfl,hM⟩
  obtain ⟨hA,hB,_⟩ := axisOne_lift_stats hDe hMe hc (hn.symm ▸ hh)
  have ha : A.degree < (M.natDegree:WithBot ℕ) :=
    hA.trans_le degree_le_natDegree
  have hsmall : (D*A).degree < ((n-1:ℕ):WithBot ℕ) :=
    (gb_brun_low_offset hD ha).trans_le (by exact_mod_cast (by omega : D.natDegree+M.natDegree ≤ n-1))
  have hB : M*B=D*A+H := hB
  have hmdeg (Z : MonicDegK K a) : ((D*M)*Z.val).natDegree = n-1 := by
    rw [(hD.mul hM).natDegree_mul Z.property.1,hD.natDegree_mul hM,Z.property.2]
    omega
  have hlt (Z : MonicDegK K a) : (D*A).degree < ((D*M)*Z.val).degree := by
    rw [degree_eq_natDegree ((hD.mul hM).mul Z.property.1).ne_zero,hmdeg]
    exact hsmall
  let lift (Z : MonicDegK K a) : MonicDegK K (n-1) :=
    ⟨(D*M)*Z.val+D*A, ((hD.mul hM).mul Z.property.1).add_of_left (hlt Z),
      by rw [natDegree_add_eq_left_of_degree_lt (hlt Z),hmdeg]⟩
  let E : MonicDegK K a ↪ MonicDegK K (n-1) :=
    ⟨lift, fun X Y hxy => by
      have hE : D*M*X.val+D*A=D*M*Y.val+D*A := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel₀ (hD.mul hM).ne_zero (add_right_cancel hE))⟩
  have hFx (Z : MonicDegK K a) : (lift Z).val = D*(A+M*Z.val) := by
    change D*M*Z.val+D*A=D*(A+M*Z.val)
    ring
  have hFy (Z : MonicDegK K a) : (lift Z).val+H = M*(D*Z.val+B) := by
    change D*M*Z.val+D*A+H=M*(D*Z.val+B)
    rw [mul_add,hB]
    ring
  let T := compactCRTLayer (n-1) D M H
  have hs : univ.map E ⊆ T := by
    intro F hF
    obtain ⟨Z,_,rfl⟩ := mem_map.mp hF
    change lift Z ∈ compactCRTLayer (n-1) D M H
    exact mem_compactCRTLayer.mpr ⟨⟨_,hFx Z⟩,⟨_,hFy Z⟩⟩
  have hT : univ.map E = T := by
    apply eq_of_subset_of_card_le hs
    rw [card_map,card_univ,card_monicDegK]
    have hv := card_compactCRTLayer_coprime H hD hM hc (by omega : D.natDegree+M.natDegree ≤ n-1)
    change (compactCRTLayer (n-1) D M H).card ≤ qK K^a
    rw [hv,show n-1-(D.natDegree+M.natDegree)=a by omega]
  change (∑ F ∈ T, g (F.val /ₘ D) ((F.val+H) /ₘ M)) / (qK K:ℝ)^a = _
  rw [compactLow_full_expect,←hT,sum_map]
  congr 1
  apply sum_congr rfl
  intro Z _
  change g ((lift Z).val /ₘ D) (((lift Z).val+H) /ₘ M) = _
  rw [hFy Z,hFx Z,mul_divByMonic_cancel_left _ hD,mul_divByMonic_cancel_left _ hM]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_low_crt_unit_abs {n i j : ℕ} {h : K[X]}
    (hij : i+j ≤ n-1) (D : MonicDegK K i) (M : MonicDegK K j) (hc : IsCoprime D.val M.val) :
    |∑ F ∈ compactCRTLayer (n-1) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
        (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0| ≤
      (qK K:ℝ)^(n-1-i-j) := by
  calc
    _ ≤ ∑ F ∈ compactCRTLayer (n-1) D.val M.val h,
        |if IsCoprime h (F.val /ₘ D.val) then (muK (F.val /ₘ D.val):ℝ)*
          (muK ((F.val+h) /ₘ M.val):ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F ∈ compactCRTLayer (n-1) D.val M.val h,(1:ℝ) := by
      apply sum_le_sum
      intro F _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (by exact_mod_cast abs_muK_le_one (F.val /ₘ D.val))
          (by exact_mod_cast abs_muK_le_one ((F.val+h) /ₘ M.val)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · norm_num
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have he := card_compactCRTLayer_coprime (n := n-1) h D.property.1 M.property.1 hc
        (by rwa [D.property.2,M.property.2])
      rw [he,D.property.2,M.property.2,Nat.cast_pow,show n-1-(i+j)=n-1-i-j by omega]

set_option maxHeartbeats 4000000 in
theorem goldbach_low_cell_remove_outer_square {n i j b : ℕ} {h : K[X]}
    (hij : i+j ≤ n-1) (hn : 1 ≤ n) (hm : h.Monic) (hh : h.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) h →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |∑ F ∈ compactCRTLayer (n-1) D.val M.val h, if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0|
        / (qK K:ℝ)^(n-1-i-j) ≤ R) :
    |goldbachCofactorCell n h i j|/(qK K:ℝ)^(n-1) ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [goldbach_cofactor_plain hn hm hh (show i ≤ n-1 by omega) (show j ≤ n by omega),
    goldbachGatedBracket,compactBrun_bracket_CRT]
  simp only [one_mul]
  let S := fun D : MonicDegK K i => fun M : MonicDegK K j =>
    if IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) h then
      ∑ F ∈ compactCRTLayer (n-1) D.val M.val h,
        if IsCoprime h (F.val /ₘ D.val) then
          (muK (F.val /ₘ D.val):ℝ)*(muK ((F.val+h) /ₘ M.val):ℝ) else 0
    else 0
  let R₁ (D : MonicDegK K i) : ℝ := if compactLowSquareBad b D.val then 1 else 0
  let R₂ (M : MonicDegK K j) : ℝ := if compactLowSquareBad b M.val then 1 else 0
  let a := n-1-i-j
  change |∑ D,∑ M, S D M| / (qK K:ℝ)^(n-1) ≤ _
  have hq (a : ℕ) : 0 < (qK K:ℝ)^a := pow_pos (qK_cast_pos (K := K)) _
  have hBound (D : MonicDegK K i) (M : MonicDegK K j) :
      |S D M| ≤ (R+R₁ D+R₂ M)*(qK K:ℝ)^a := by
    have hR₁ : 0 ≤ R₁ D := by unfold R₁; split_ifs <;> norm_num
    have hR₂ : 0 ≤ R₂ M := by unfold R₂; split_ifs <;> norm_num
    unfold S
    split_ifs with h
    · by_cases hD : compactLowSquareBad b D.val
      · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
          (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
            (by simp only [R₁,hD,ite_true]; linarith) (hq _).le))
      · by_cases hM : compactLowSquareBad b M.val
        · exact (gb_brun_low_crt_unit_abs hij D M h.1).trans
            (((one_mul ((qK K:ℝ)^a)).symm.le).trans (mul_le_mul_of_nonneg_right
              (by simp only [R₂,hM,ite_true]; linarith) (hq _).le))
        · rw [show R₁ D=0 by simp [R₁,hD],show R₂ M=0 by simp [R₂,hM],add_zero,add_zero]
          exact (div_le_iff₀ (hq a)).mp (hlocal D M h.1 h.2 hD hM)
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (hq a).le
  calc
    _ ≤ (∑ D,∑ M, |S D M|)/(qK K:ℝ)^(n-1) := by
      apply div_le_div_of_nonneg_right _ (hq (n-1)).le
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ D : MonicDegK K i,∑ M : MonicDegK K j,(R+R₁ D+R₂ M)*(qK K:ℝ)^a)/(qK K:ℝ)^(n-1) :=
      div_le_div_of_nonneg_right (sum_le_sum fun D _ => sum_le_sum fun M _ => hBound D M) (hq (n-1)).le
    _ = (𝔼 D : MonicDegK K i, (𝔼 M : MonicDegK K j,(R+R₁ D+R₂ M))) := by
      simp_rw [← sum_mul,expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow,←sum_div]
      rw [show (qK K:ℝ)^(n-1) = (qK K:ℝ)^i*(qK K:ℝ)^j*(qK K:ℝ)^a by
        rw [←pow_add,←pow_add,show i+j+a=n-1 by unfold a; omega]]
      field_simp [ne_of_gt (qK_cast_pos (K := K))]
    _ ≤ _ := by
      have hi : (univ : Finset (MonicDegK K i)).Nonempty :=
        ⟨⟨Polynomial.X^i,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      have hj : (univ : Finset (MonicDegK K j)).Nonempty :=
        ⟨⟨Polynomial.X^j,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hi,expect_const hj]
      exact add_le_add (add_le_add le_rfl (compactLow_outer_square_tail (b:=b) (i:=i)))
        (compactLow_outer_square_tail (b:=b) (i:=j))

set_option maxHeartbeats 4000000 in
theorem goldbach_low_affine_bound {i j b : ℕ} (hij : i+j ≤ n-1) (hn : 1 ≤ n)
    (hm : H.Monic) (hh : H.natDegree=n) (R : ℝ) (hR : 0 ≤ R)
    (hlocal : ∀ (D : MonicDegK K i) (M : MonicDegK K j),
      IsCoprime D.val M.val → IsCoprime (D.val*M.val) H →
      ¬ compactLowSquareBad b D.val → ¬ compactLowSquareBad b M.val →
      |𝔼 Z : MonicDegK K (n-1-i-j),
        let A := (compactAxisLift D.val H M.val).1+M.val*Z.val
        let B := D.val*Z.val+(compactAxisLift D.val H M.val).2
        if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0| ≤ R) :
    |goldbachCofactorCell n H i j / (qK K:ℝ)^(n-1)| ≤
      R+((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1)+((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  rw [abs_div,abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _)]
  apply goldbach_low_cell_remove_outer_square hij hn hm hh R hR
  intro D M hc hu hD hM
  rw [← abs_of_pos (pow_pos (qK_cast_pos (K:=K)) _),← abs_div]
  let g (A B : K[X]) : ℝ := if IsCoprime H A then (muK A:ℝ)*(muK B:ℝ) else 0
  change |(∑ F ∈ compactCRTLayer (n-1) D.val M.val H, g (F.val/ₘD.val) ((F.val+H)/ₘM.val)) /
    (qK K:ℝ)^(n-1-i-j)| ≤ R
  have hdim : D.val.natDegree+M.val.natDegree+(n-1-i-j)+1=n := by
    rw [D.property.2,M.property.2]; omega
  rw [goldbach_low_CRT_lift D.property.1 M.property.1 hc hdim ⟨hh,hm⟩ g]
  exact hlocal D M hc hu hD hM

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbach_low_sqPart_le {F : K[X]} {b : ℕ}
    (hf : F.Monic) (hkeep : ¬ compactLowSquareBad b F) : (sqPartK F).natDegree ≤ b := by
  by_contra! hb
  obtain ⟨hm,_,_,he⟩ := sqPartK_props hf
  exact hkeep ⟨sqPartK F,hm,hb,⟨sqfCoreK F,he⟩⟩

end
end SuperPolyChar2.Part64

end Part64BrunLowBridge

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneEndpoint. See entry for licenses and changes.
section Part63S86CaseOneEndpoint
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

open SuperPolyChar2.Part63.EulerRelative
open SuperPolyChar2.Part47e
open Filter
open scoped Topology FourierTransform
variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def phaseProduct (n : ℕ) (t : ℝ) (Y : K[X]) :=
  ∏ P ∈ irredSuppK Y, phase n t P

set_option maxHeartbeats 4000000 in
theorem box_spectrum {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (hadm : MovingPrimePower.Admissible n h)
    (hum : U.Monic) (hc : IsCoprime h U) (hu : 5*U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r → ℕ} (hd : ∀ i, (n:ℝ)/x ≤ d i)
    (he : (∑ i, d i) = n - U.natDegree) (t : ℝ) :
    (n:ℝ) * boxMass h U (phaseProduct n t) d ≤
      ((principalCost K + 1) * movingSingular h * (ratio U)^2 * volume K d) *
        (1+|t|)^(YExp+1) := by
  let z := freqCut n t
  let m := n/100 + 12*z
  let a := ⌈(n:ℝ)/x⌉₊
  let W := tagBudget K x n
  let u := phase (K:=K) n t
  let E := moduli (h*U) n z u
  let β := upperCoeff (h*U) z u
  let V := movingSingular h * (ratio U)^2 * (1+|t|)^(YExp+1)
  let H := principalCost K * V / n
  let err := ((m:ℝ)+1)*W*(((m:ℝ)+1+h.natDegree)^r+r*(m:ℝ)*Real.exp 3)/(qK K:ℝ)^a
  have hn : 0 < n := by
    by_contra! h'
    simp only [show n=0 by omega, Nat.cast_zero,zero_div] at hy
    linarith
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have hz : 1000*z ≤ n := by
    have hh := freqCut_degrees (δ:=1) (by norm_num) le_rfl n t t
    unfold z
    omega
  have hm : 1000*m ≤ 22*n := by unfold m; omega
  have hd' (i) : a ≤ d i := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+a) ≤ ∑ i,d i := by rw [he]; exact degree_room hx hy hm hu
  have hem (M) (hM : M∈ E) : M.Monic ∧ IsCoprime h M ∧ M.natDegree ≤ m := by
    obtain ⟨h1,h2,h3⟩ := modulus_spec hM
    exact ⟨h1,h2.of_isCoprime_of_dvd_left (dvd_mul_right ..),h3⟩
  have hw : 0 ≤ W := by unfold W tagBudget; positivity
  have hu0 (P : K[X]) : 0 ≤ u P := freqWeight_nonneg ..
  have hb (M) (hM : M∈ E) : |β M| ≤ W := coeff_budget hM hu0 (by linarith)
  have hg (P) (hp : P ∈ primeBox h d) :
      phaseProduct n t (U*(∏ i,P i)+h) ≤ expansion E β (U*(∏ i,P i)+h) :=
    shifted_box_sieve hadm.2.1 hum hc (by omega) z hu0
      (fun _ => freqWeight_le_two ..) (phase_low hn t) P hp
  have hs := movingSingular_ge_ninth hadm.2.2
  have hs0 : 0 ≤ movingSingular h := by linarith
  have hv : 1/9 ≤ V := by
    exact hs.trans (le_trans
      (le_mul_of_one_le_right hs0 (one_le_pow₀ (ratio_ge_one hum)))
      (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))))
  have hp := principalCost_nonneg K
  have hpH : 0 ≤ H := by unfold H V; positivity
  have hmain : (∑ M∈ E, β M * density U M) ≤ H := by
    apply (le_div_iff₀' n0).mpr
    apply (phase_principal hadm.1 hadm.2.2 hum hn t).trans_eq
    unfold V
    ring
  have herr : (n:ℝ)*err ≤ V := by
    have hdg : h.natDegree ≤ n := by
      have h' := hadm.2.1
      rw [degree_eq_natDegree hadm.1] at h'
      exact (WithBot.coe_lt_coe.mp h').le
    exact (paid m r _ (by omega) hr hdg).trans hv
  have hh := common_power hadm.1 U ha hd' hroom E β hem hw hb hg hpH hmain
  apply (mul_le_mul_of_nonneg_left hh n0.le).trans
  change (n:ℝ)*((H+err)*volume K d) ≤ _
  rw [← mul_assoc, mul_add,show (n:ℝ)*H = principalCost K*V by unfold H;field_simp]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (volume_nonneg d)).trans_eq
  unfold V
  ring

open MeasureTheory (Integrable integral_nonneg integral_mono_of_nonneg integral_const_mul
  integral_finsetSum ae_of_all)

set_option maxHeartbeats 4000000 in
def boxCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  (principalCost K + 1) * FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem boxCost_nonneg (K : Type*) [Field K] [Fintype K] :
    0 ≤ boxCost K :=
  mul_nonneg (add_nonneg (principalCost_nonneg K) zero_le_one)
    (integral_nonneg fun _ => by positivity)

set_option maxHeartbeats 4000000 in
theorem fixed_box {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (hadm : MovingPrimePower.Admissible n h)
    (hum : U.Monic) (hc : IsCoprime h U) (hu : 5*U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r → ℕ} (hd : ∀ i, (n:ℝ)/x ≤ d i)
    (he : (∑ i, d i) = n - U.natDegree) :
    boxMass h U (fun Y => |fixedGammaUnnormalized n Y|) d ≤
      boxCost K * movingSingular h * (ratio U)^2 * volume K d := by
  let Y (P : Fin r → K[X]) := U*(∏ i,P i) + h
  let A (P : Fin r → K[X]) (t : ℝ) := (n:ℝ)*S86CaseTwo.spectrum spliceSchwartz n (Y P) t
  let L (t : ℝ) := ‖(𝓕 spliceSchwartz : SchwartzMap ℝ ℂ) t‖
  let B (t : ℝ) := (1+|t|)^(YExp+1) * L t
  let C := (principalCost K + 1)*movingSingular h*(ratio U)^2*volume K d
  have hi : Integrable B := schwartz_weighted_L1 (𝓕 spliceSchwartz) _
  have ha (P) : Integrable (A P) := (spectrum_integrable spliceSchwartz n (Y P)).const_mul _
  have hform (P) (hp : P ∈ primeBox h d) :
      |fixedGammaUnnormalized n (Y P)| ≤ ∫ t : ℝ, A P t := by
    have hm := (shifted_box_spec hadm.2.1 hum hc (by omega) hp).1
    unfold fixedGammaUnnormalized A
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),fixedGamma_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (schwartz_mobius_majorant hm spliceSchwartz n 0)
      (Nat.cast_nonneg n)
  have hpoint (t) : (∑ P ∈ primeBox h d, A P t) ≤ C * B t := by
    have e : (∑ P ∈ primeBox h d, A P t) =
        (n:ℝ)*boxMass h U (phaseProduct n t) d * L t := by
      rw [boxMass,mul_sum,sum_mul]
      apply sum_congr rfl
      intro P _
      unfold A S86CaseTwo.spectrum phaseProduct L phase Y
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (box_spectrum hx hy paid hadm hum hc hu hr hd he t)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  apply (sum_le_sum hform).trans
  rw [← integral_finsetSum _ (fun P _ => ha P)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t =>
    sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg n) (spectrum_nonneg _ _ _ t)))
    (hi.const_mul C) (ae_of_all _ hpoint)).trans_eq
  rw [integral_const_mul]
  change C * FourierMoment spliceSchwartz (YExp+1) = _
  unfold C boxCost
  ring

set_option maxHeartbeats 4000000 in
theorem actual_boxes {x : ℝ} (hx : 20000 < x) {n : ℕ} (hy : 1 ≤ (n:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h : K[X]} (hadm : MovingPrimePower.Admissible n h) :
    BoxEstimate x n h (fun Y => |fixedGammaUnnormalized n Y|) (s86MovingScale n h * boxCost K) := by
  intro U hum hc hu _ r _ hr d hd he
  apply (fixed_box hx hy paid hadm hum hc hu hr hd he).trans_eq
  have hdeg : U.natDegree ≤ n := by omega
  rw [volume_eq,he, ← mul_div_assoc]
  apply congrArg (fun t : ℝ => t / ∏ i,(d i:ℝ))
  unfold s86MovingScale ThreeSmallest.sieve ratio size
  have hp := pow_pos (qK_cast_pos (K:=K)) U.natDegree
  rw [show (qK K:ℝ)^n = (qK K:ℝ)^(n - U.natDegree) * (qK K:ℝ)^U.natDegree from
    by rw [←pow_add,Nat.sub_add_cancel hdeg]]
  field_simp

set_option maxHeartbeats 4000000 in
theorem s86_caseOne_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 20000 < x →
      ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
        (∑ F ∈ family x n h, entry x n h (fun Y => |fixedGammaUnnormalized n Y|) F) ≤
          s86MovingScale n h * (C * smoothCollarRate x) := by
  obtain ⟨C,hC,hb⟩ := family_bound
  refine ⟨boxCost K * C,mul_nonneg (boxCost_nonneg K) hC,?_⟩
  intro x hx
  filter_upwards [paid_eventually (K:=K) hx,eventually_ge_atTop ⌈x⌉₊] with n hp hn
  intro h ha
  have hy : 1 ≤ (n:ℝ)/x := by
    rw [le_div_iff₀ (by linarith : 0 < x),one_mul]
    exact Nat.ceil_le.mp hn
  have hB : 0 ≤ s86MovingScale n h * boxCost K := by
    have hs := (by norm_num : (0:ℝ) ≤ 1/9).trans (movingSingular_ge_ninth ha.2.2)
    exact mul_nonneg (mul_nonneg (by positivity) hs) (boxCost_nonneg K)
  exact (hb x hx n hy h _ _ (fun _ => abs_nonneg _) hB (actual_boxes hx hy hp ha)).trans_eq
    (by ring)

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneEndpoint

-- Adapted for this bundle from SuperPolyChar2.Part64CollarLight. See entry for licenses and changes.
section Part64CollarLight
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86.CaseOne SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52LocalDensity
open SuperPolyChar2.Part63.EulerRelative
open scoped Classical Topology FourierTransform
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem divisor_majorant_nonneg (D Y : K[X]) (k z : ℕ) {u : K[X]→ℝ}
    (u₀ : ∀ P,0≤ u P) (u₁ : ∀ P∈ primeBand K 2 z, u P≤1) :
    0≤ expansion (moduli D k z u) (upperCoeff D z u) Y := by
  rw [expansion_eq]
  apply mul_nonneg
  · exact sum_nonneg fun T _ => by split; exact tagWeight_nonneg T; exact le_rfl
  · apply le_trans _ (low_pointwise D Y z u₀ u₁)
    apply prod_nonneg
    intro P _
    unfold divFactor
    split
    · exact u₀ P
    · exact zero_le_one

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem opposite_gate {h U : K[X]} {r : ℕ} {d : Fin r → ℕ}
    {P : Fin r→K[X]} (hc : IsCoprime h U) (hp : P ∈ primeBox h d) :
    IsCoprime (h*U) (U*(∏ i,P i)+h) := by
  have hcop : IsCoprime h (∏ i,P i) := IsCoprime.prod_right (fun i _ => by
    obtain ⟨hi,hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
    exact ((mem_monicIrredFinsetK_iff.mp hi).2.1.coprime_iff_not_dvd.mpr hd).symm)
  apply IsCoprime.mul_left
  · simpa only [mul_one] using (hc.mul_right hcop).add_mul_left_right 1
  · rw [add_comm]
    exact hc.symm.add_mul_left_right _

set_option maxHeartbeats 4000000 in
def guardedPhase (k : ℕ) (t : ℝ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then phaseProduct k t Y else 0

set_option maxHeartbeats 4000000 in
def guardedGamma (k : ℕ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then |fixedGammaUnnormalized k Y| else 0

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem guardedGamma_nonneg (k : ℕ) (Y : K[X]) : 0 ≤ guardedGamma k Y := by
  unfold guardedGamma
  split
  · positivity
  · exact le_rfl

set_option maxHeartbeats 4000000 in
private theorem ceil_gap {x : ℝ} (hx : 1≤ x) {n l : ℕ}
    (H : n-1≤ l) : ⌈(n:ℝ)/x⌉₊ ≤ ⌈(l:ℝ)/x⌉₊+1 := by
  have x₀ : 0< x := by linarith
  have h : (n:ℝ) ≤ l+1 := by exact_mod_cast (show n≤ l+1 by omega)
  have hn : (n:ℝ)/x ≤ (l:ℝ)/x + 1 := by
    rw [div_le_iff₀ x₀, add_mul,div_mul_cancel₀ _ x₀.ne',one_mul]
    linarith only [h,hx]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add,Nat.cast_one]
  exact hn.trans (add_le_add (Nat.le_ceil _) le_rfl)

set_option maxHeartbeats 4000000 in
private theorem ceil_small {x : ℝ} (hx : 20000< x) {l : ℕ} (h : 1≤(l:ℝ)/x) :
    1000*⌈(l:ℝ)/x⌉₊ ≤ l := by
  have x₀ : 0< x := by linarith
  have ca := Nat.ceil_lt_add_one (show 0 ≤ (l:ℝ)/x by positivity)
  have H : 20000*((l:ℝ)/x) ≤ l := by
    rw [←mul_div_assoc,div_le_iff₀ x₀]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) l)
  exact_mod_cast (show (1000:ℝ)*⌈(l:ℝ)/x⌉₊≤ l by linarith only [h,ca,H])

set_option maxHeartbeats 4000000 in
private theorem tagBudget_mono' {x : ℝ} (hx : 0< x) {k n : ℕ} (kn : k≤ n) :
    tagBudget K x k ≤ tagBudget K x n := by
  unfold tagBudget
  have h : (k:ℝ)/x ≤ (n:ℝ)/x := div_le_div_of_nonneg_right (by exact_mod_cast kn) hx.le
  exact pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    (by have q := Nat.ceil_mono h; omega)

set_option maxHeartbeats 4000000 in
theorem unequal_light_box_spectrum {x : ℝ} (hx : 20000< x) {n k l : ℕ} (hn : 5000≤ n)
    (hk : n-1≤ k ∧ k≤ n) (hl : n-1≤ l ∧ l≤ n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤ n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤ d i) (he : (∑ i,d i)=l-U.natDegree) (t : ℝ) :
    (k:ℝ)*boxMass h U (guardedPhase k t) d ≤
      ((principalCost K + (qK K:ℝ))*movingSingular h*(ratio U)^2*volume K d) *
        (1 + |t|)^(YExp+1) := by
  let q : ℝ := qK K
  let z := freqCut k t
  let m := k/100 + 12*z
  let a := ⌈(l:ℝ)/x⌉₊
  let W := tagBudget K x n
  let u := phase (K:=K) k t
  let E := moduli (h*U) k z u
  let β := upperCoeff (h*U) z u
  let V := movingSingular h * (ratio U)^2 * (1 + |t|)^(YExp+1)
  let H := principalCost K * V / k
  let num := ((m:ℝ)+1)*W*(((m:ℝ)+1+h.natDegree)^r+r*(m:ℝ)*Real.exp 3)
  let err := num/q^a
  have q₀ : 0< q := qK_cast_pos (K:=K)
  have q₁ : 1≤ q := by linarith [qK_cast_ge_two (K:=K)]
  have x₀ : 0< x := by linarith
  have k₁ : 0< k := by omega
  have k₀ : 0<(k:ℝ) := by exact_mod_cast k₁
  have ha : 0< a := Nat.ceil_pos.mpr (by linarith)
  have hz : 1000*z≤ k := by
    have e := freqCut_degrees (δ:=1) (by norm_num) le_rfl k t t
    have f := le_max_right (freqCut ((1:ℝ)*k) t) (freqCut k t)
    unfold z
    omega
  have hm : 1000*m≤22*k := by unfold m; omega
  have hd' (i) : a≤ d i := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+a)≤∑ i,d i := by
    have A := ceil_small hx ly
    rw [he]
    unfold a
    omega
  have hspec (M) (hM : M∈ E) : M.Monic ∧ IsCoprime h M ∧ M.natDegree≤ m := by
    obtain ⟨h1,h2,h3⟩ := modulus_spec hM
    exact ⟨h1,h2.of_isCoprime_of_dvd_left (dvd_mul_right ..),h3⟩
  have w₀ : 0≤ W := by unfold W tagBudget; positivity
  have u₀ (P : K[X]) : 0≤ u P := freqWeight_nonneg ..
  have hβ (M) (hM : M∈ E) : |β M| ≤ W :=
    (coeff_budget hM u₀ x₀).trans (tagBudget_mono' x₀ hk.2)
  have hmaj (P) (hp : P∈ primeBox h d) :
      guardedPhase k t (U*(∏ i,P i)+h) ≤ expansion E β (U*(∏ i,P i)+h) := by
    let Y := U*(∏ i,P i)+h
    by_cases hy : Y.Monic ∧ Y.natDegree=k
    · rw [show guardedPhase k t Y = phaseProduct k t Y by rw [guardedPhase,ite_eq_left hy]]
      have pack := pack_upper hy.1 (opposite_gate uc hp) z u₀
        (fun _ => freqWeight_le_two ..) (phase_low k₁ t)
      rw [hy.2] at pack
      exact pack
    · rw [show guardedPhase k t Y=0 by rw [guardedPhase,ite_eq_right hy]]
      exact divisor_majorant_nonneg (h*U) Y k z u₀ (phase_low k₁ t)
  have hs := movingSingular_ge_ninth adm
  have hs₀ : 0 ≤ movingSingular h := by linarith
  have hv : 1/9 ≤ V :=
    hs.trans (le_trans (le_mul_of_one_le_right hs₀ (one_le_pow₀ (ratio_ge_one um)))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))))
  have hH : 0≤ H := div_nonneg (mul_nonneg (principalCost_nonneg K) (by linarith)) k₀.le
  have principal : (∑ M∈ E,β M*density U M) ≤ H := by
    apply (le_div_iff₀' k₀).mpr
    apply (phase_principal h0 adm um k₁ t).trans_eq
    unfold V
    ring
  have error : (k:ℝ)*err ≤ q*V := by
    let b := ⌈(n:ℝ)/x⌉₊
    have bab : b≤ a+1 := ceil_gap (by linarith only [hx]) hl.1
    have p : q^b≤ q^a*q := by rw [←pow_succ]; exact pow_le_pow_right₀ q₁ bab
    have G : 1/q^a ≤ q/q^b := by
      apply (div_le_div_iff₀ (pow_pos q₀ _) (pow_pos q₀ _)).mpr
      rw [one_mul,mul_comm q]
      exact p
    have N : (k:ℝ)≤ n := by exact_mod_cast hk.2
    have ee : (n:ℝ)*(num/q^b) ≤ 1/9 := paid m r _ (by omega) hr dh
    have dn : 0≤ num := by unfold num; positivity
    calc
      _ ≤ (n:ℝ)*err := mul_le_mul_of_nonneg_right N (by positivity)
      _ ≤ (n:ℝ)*(num*(q/q^b)) := by
        unfold err
        rw [div_eq_mul_one_div]
        gcongr
      _ = q*((n:ℝ)*(num/q^b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ee.trans hv) q₀.le
  have R := common_power h0 U ha hd' hroom E β hspec w₀ hβ hmaj hH principal
  apply (mul_le_mul_of_nonneg_left R k₀.le).trans
  change (k:ℝ)*((H+err)*volume K d) ≤ _
  rw [←mul_assoc,mul_add,show (k:ℝ)*H=principalCost K*V by unfold H;field_simp]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl error) (volume_nonneg d)).trans_eq
  unfold V q
  ring

open MeasureTheory (Integrable integral_nonneg integral_mono_of_nonneg integral_const_mul
  integral_finsetSum ae_of_all)

set_option maxHeartbeats 4000000 in
def unequalBoxCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  (principalCost K + (qK K:ℝ))*FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem unequalBoxCost_nonneg : 0≤ unequalBoxCost K :=
  mul_nonneg (add_nonneg (principalCost_nonneg K) (by positivity))
    (integral_nonneg fun _ => by positivity)

set_option maxHeartbeats 4000000 in
theorem unequal_light_fixed_box {x : ℝ} (hx : 20000< x) {n k l : ℕ} (hn : 5000≤ n)
    (hk : n-1≤ k ∧ k≤ n) (hl : n-1≤ l ∧ l≤ n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤ n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤ d i) (he : (∑ i,d i)=l-U.natDegree) :
    boxMass h U (guardedGamma k) d ≤
      unequalBoxCost K * movingSingular h * (ratio U)^2 * volume K d := by
  let Y (P : Fin r → K[X]) := U*(∏ i,P i)+h
  let A (P : Fin r → K[X]) (t : ℝ) :=
    if (Y P).Monic ∧ (Y P).natDegree=k then
      (k:ℝ)*S86CaseTwo.spectrum spliceSchwartz k (Y P) t else 0
  let L (t : ℝ) := ‖(𝓕 spliceSchwartz : SchwartzMap ℝ ℂ) t‖
  let B (t : ℝ) := (1+|t|)^(YExp+1)*L t
  let C := (principalCost K + (qK K:ℝ))*movingSingular h*(ratio U)^2*volume K d
  have bi : Integrable B := schwartz_weighted_L1 (𝓕 spliceSchwartz) _
  have ai (P) : Integrable (A P) := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simpa only [A,ite_eq_left P0] using (spectrum_integrable spliceSchwartz k (Y P)).const_mul (k:ℝ)
    · simp only [A,ite_eq_right P0]; exact MeasureTheory.integrable_zero _ _ _
  have an (P) (t : ℝ) : 0≤ A P t := by
    unfold A
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (spectrum_nonneg _ _ _ _)
    · exact le_rfl
  have M (P : Fin r → K[X]) (_ : P∈ primeBox h d) :
      guardedGamma k (Y P) ≤ ∫ t : ℝ,A P t := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simp only [guardedGamma,A,ite_eq_left P0]
      rw [fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
        fixedGamma_abs,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (schwartz_mobius_majorant P0.1 spliceSchwartz k 0)
        (Nat.cast_nonneg k)
    · simp only [guardedGamma,A,ite_eq_right P0,MeasureTheory.integral_zero,le_refl]
  have point (t : ℝ) : (∑ P ∈ primeBox h d,A P t) ≤ C*B t := by
    have e : (∑ P ∈ primeBox h d,A P t) =
        (k:ℝ)*boxMass h U (guardedPhase k t) d * L t := by
      rw [boxMass,mul_sum,sum_mul]
      apply sum_congr rfl
      intro P _
      by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
      · simp only [Y] at P0
        unfold A guardedPhase L phaseProduct phase S86CaseTwo.spectrum Y
        rw [ite_eq_left P0,ite_eq_left P0]
        ring
      · simp only [Y] at P0
        unfold A guardedPhase Y
        rw [ite_eq_right P0,ite_eq_right P0,mul_zero,zero_mul]
    rw [e]
    exact (mul_le_mul_of_nonneg_right
      (unequal_light_box_spectrum hx hn hk hl ly paid h0 dh adm um uc ud hr hd he t)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  apply (sum_le_sum M).trans
  rw [←integral_finsetSum _ (fun P _ => ai P)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t => sum_nonneg fun P _ => an P t))
    (bi.const_mul C) (ae_of_all _ point)).trans_eq
  rw [integral_const_mul]
  change C*FourierMoment spliceSchwartz (YExp+1) = _
  unfold C unequalBoxCost
  ring

set_option maxHeartbeats 4000000 in
theorem unequal_light_boxes {x : ℝ} (hx : 20000< x) {n k l : ℕ} (hn : 5000≤ n)
    (hk : n-1≤ k ∧ k≤ n) (hl : n-1≤ l ∧ l≤ n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h : K[X]} (h0 : h≠0) (dh : h.natDegree≤ n)
    (adm : qK K=2 → X*(X+1)∣h) :
    BoxEstimate x l h (guardedGamma k) (s86MovingScale l h * unequalBoxCost K) := by
  intro U um uc ud _ r _ rr d dd de
  apply (unequal_light_fixed_box hx hn hk hl ly paid h0 dh adm um uc ud rr dd de).trans_eq
  have hdeg : U.natDegree ≤ l := by omega
  rw [volume_eq,de, ←mul_div_assoc]
  apply congrArg (fun t : ℝ => t / ∏ i,(d i:ℝ))
  unfold s86MovingScale S86.ThreeSmallest.sieve ratio size
  have hp := pow_pos (qK_cast_pos (K:=K)) U.natDegree
  rw [show (qK K:ℝ)^l = (qK K:ℝ)^(l-U.natDegree) * (qK K:ℝ)^U.natDegree from
    by rw [←pow_add,Nat.sub_add_cancel hdeg]]
  field_simp

set_option maxHeartbeats 4000000 in
theorem unequal_light_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0≤ C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h≠0 → h.natDegree≤ n → (qK K=2 → X*(X+1)∣h) →
      ∀ k l : ℕ, n-1≤ k → k≤ n → n-1≤ l → l≤ n →
      (∑ F∈ family x l h, entry x l h (guardedGamma k) F) ≤
        s86MovingScale l h * (C * smoothCollarRate x) := by
  obtain ⟨C,C₀,T⟩ := family_bound
  have D₀ : 0≤ unequalBoxCost K := unequalBoxCost_nonneg
  refine ⟨unequalBoxCost K*C,mul_nonneg D₀ C₀,?_⟩
  intro x hx
  filter_upwards [paid_eventually (K:=K) hx, eventually_ge_atTop 5000,
    eventually_ge_atTop (⌈x⌉₊+1)] with n P N₀ N₁
  intro h hh hd HA k l k₁ k₂ l₁ l₂
  have ly : 1≤(l:ℝ)/x := by
    rw [le_div_iff₀ (by linarith only [hx] : 0< x),one_mul]
    exact Nat.ceil_le.mp (show ⌈x⌉₊≤ l by omega)
  have pos : 0 ≤ s86MovingScale l h * unequalBoxCost K :=
    mul_nonneg (mul_nonneg (by positivity)
      ((by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth HA))) D₀
  exact (T x hx l ly h _ _ (guardedGamma_nonneg k) pos
      (unequal_light_boxes hx N₀ ⟨k₁,k₂⟩ ⟨l₁,l₂⟩ ly P hh hd HA)).trans_eq (by ring)

end
end SuperPolyChar2.Part64

end Part64CollarLight

-- Adapted for this bundle from SuperPolyChar2.Part64CollarMassCore. See entry for licenses and changes.
section Part64CollarMassCore
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite66x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def absoluteEntry (x : ℝ) (m k : ℕ) (h F : K[X]) : ℝ :=
  |movingSmoothCollar m (s86SmoothDegreeWeight x m) F| * guardedGamma k (F+h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def heavyConst (K : Type*) [Field K] [Fintype K] : ℝ :=
  freqDecayConst K * FourierMoment collarSchwartz (FExp+1) * FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavyConst_nonneg : 0≤ heavyConst K := by
  unfold heavyConst
  apply mul_nonneg (mul_nonneg _ (integral_nonneg fun _ => by positivity)) (integral_nonneg fun _ => by positivity)
  unfold freqDecayConst freqConst Part52JointBinBound.rate
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem guarded_heavy {n m k : ℕ} (hn : 3≤ n) (hm : n-1≤ m ∧ m≤ n) (hk : n-1≤ k ∧ k≤ n)
    {h : K[X]} (h0 : h≠0) (ha : qK K=2 → X*(X+1)∣h) {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    (∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        absoluteEntry (1/δ) m k h F.val else 0) / (qK K:ℝ)^m ≤
      heavyConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) := by
  have mp : 0 < m := by omega
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  have c : 0 ≤ δ*(m:ℝ)*(k:ℝ) := by positivity
  let f := collarSchwartz
  let g := spliceSchwartz
  have point (F : MonicDegK K m) :
      (if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then absoluteEntry (1/δ) m k h F.val else 0) ≤
      (δ*(m:ℝ)*(k:ℝ))*(if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        ‖schwartzMu f (δ*m) ((m:ℝ)/2) F.val‖*‖schwartzMu g k 0 (F.val+h)‖ else 0) := by
    by_cases hh : GoodPair n h F.val ∧ heavySmoothRegion δ m F.val
    · rw [ite_eq_left hh,ite_eq_left hh]
      unfold absoluteEntry guardedGamma
      split
      · have N := normalized_collar_abs mp F.prop.1 F.prop.2 d0
        rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at N
        rw [N,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
        unfold f g
        apply le_of_eq
        ring
      · simp only [mul_zero]
        positivity
    · rw [ite_eq_right hh,ite_eq_right hh,mul_zero]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun F _ => point F) (by positivity)).trans
  rw [←mul_sum,mul_div_assoc]
  exact (unequal_heavy_schwartz hn hm hk d0 d1 h0 ha f g ((m:ℝ)/2) 0).trans_eq (by unfold heavyConst f g; ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_adjacent_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {δ : ℝ} (d0 : 0<δ) (d1 : δ≤1) :
    ∃ C : ℝ, 0< C ∧ ∀ {n m : ℕ} {h : K[X]}, n-1≤ m → m≤ n →
      (∑ F ∈ sqfullExceptional (K:=K) δ m, if GoodPair n h F.val then
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)/(qK K:ℝ)^m ≤
        C*(qK K:ℝ)^(-δ*m/4:ℝ) := by
  obtain ⟨B,b₀,T⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=δ/8) (by positivity)
  let q : ℝ := qK K
  have q₀ : 0< q := qK_cast_pos (K:=K)
  have q₁ : 1< q := by linarith [qK_cast_ge_two (K:=K)]
  let V := (1-q^(-(1/2:ℝ)))⁻¹ ^2
  have v₀ : 0< V := by
    unfold V
    have hlt : q^(-(1/2:ℝ))<1 := by
      rw [Real.rpow_neg q₀.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow q₁ (by norm_num))
    exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hlt))
  refine ⟨B^2*V*q^(3/4:ℝ),by positivity,?_⟩
  intro n m h hl hu
  let E := sqfullExceptional (K:=K) δ m
  let W := B*q^((δ/8)*n)
  have part (F : MonicDegK K m) : (if GoodPair n h F.val then
      ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0)≤ W^2 := by
    split
    · rename_i hf
      rw [pow_two]
      have g (G : K[X]) (gM : G.Monic) (gD : G.natDegree≤ n) :
          ((monicDivisorsK G).card:ℝ) ≤ W :=
        (T G gM).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le q₁.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast gD) (by positivity))) b₀.le)
      exact mul_le_mul (g _ F.prop.1 (by rw [F.prop.2]; exact hu)) (g _ hf.2.1 hf.2.2)
        (Nat.cast_nonneg _) (by positivity)
    · positivity
  have nn : (n:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show n≤ m+1 by omega)
  have ep : (1:ℝ)/2-δ*m/2+(δ/8*n)*2≤3/4+(-δ*m/4) := by
    nlinarith only [mul_le_mul_of_nonneg_left nn d0.le,d1]
  change _/q^m ≤ _
  calc
    _ ≤ (∑ _F∈ E,W^2)/q^m :=
      div_le_div_of_nonneg_right (sum_le_sum fun F _=> part F) (by positivity)
    _ = ((E.card:ℝ)/q^m)*W^2 := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ V*q^(1/2-δ*m/2:ℝ)*W^2 :=
      mul_le_mul_of_nonneg_right (exceptional_card d0.le m) (by positivity)
    _ = B^2*V*q^(1/2-δ*m/2+(δ/8*n)*2:ℝ) := by
      unfold W
      rw [mul_pow,←Real.rpow_mul_natCast q₀.le,Real.rpow_add q₀]
      norm_num
      ring
    _ ≤ B^2*V*q^(3/4+(-δ*m/4):ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁.le ep) (by positivity)
    _ = _ := by rw [Real.rpow_add q₀,mul_assoc,mul_assoc]; ring

omit [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_divisor_bound {m k : ℕ} (hm : 0 < m) {h : K[X]} {δ : ℝ}
    (d0 : 0<δ) (d1 : δ≤1) (F : MonicDegK K m) :
    absoluteEntry (1/δ) m k h F.val ≤
      ((m:ℝ)*(k:ℝ)*supBound collarSchwartz*supBound spliceSchwartz) *
        ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card := by
  unfold absoluteEntry guardedGamma
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  split
  · have Z := normalized_collar_abs hm F.prop.1 F.prop.2 d0
    rw [abs_div,abs_of_pos mr,div_eq_iff mr.ne'] at Z
    rw [Z,fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),fixedGamma_abs]
    have A := schwartzMu_divisor_bound collarSchwartz (δ*m) ((m:ℝ)/2) F.val
    have B := schwartzMu_divisor_bound spliceSchwartz k 0 (F.val+h)
    have P := mul_le_of_le_one_left (norm_nonneg (schwartzMu collarSchwartz (δ*m) ((m:ℝ)/2) F.val)) d1
    have M := (mul_le_mul_of_nonneg_right (P.trans A) mr.le)
    exact (mul_le_mul M (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg k))
      (by positivity) (mul_nonneg (mul_nonneg (supBound_nonneg _) (Nat.cast_nonneg _)) mr.le)).trans_eq
      (by ring)
  · rw [mul_zero]
    unfold supBound
    positivity

end
end SuperPolyChar2.Part64

end Part64CollarMassCore

