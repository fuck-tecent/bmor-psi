import Conjectures.Goldbach.Ogp04BoxesMain.FinalBand

/- Blocks -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma big {L : ℝ} (hl : exp 1000000 ≤ L) : 1000 ≤ L := by
  linarith [add_one_le_exp 1000000]

lemma last_pos {X L : ℝ} {p : G} (hp : p ∈ lastBand X L) : 0 < N p :=
  npos (((last_primes X L).1.1 _ hp).ne_zero)

lemma last_log {X L : ℝ} {p : G} (hp : p ∈ lastBand X L) :
    Astar X ≤ log (N p) ∧ log (N p) < Astar X*L^60 := by
  refine ⟨(last_primes X L).2 _ hp,(log_lt_iff_lt_exp (last_pos hp)).mpr ?_⟩
  have h := (mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).2
  have h1 : 0 < ⌈exp (Astar X*L^60)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  rw [N,normG,← B2S.norm_g]
  exact Nat.lt_ceil.mp (by omega)

lemma log_two_rng : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma price_log {a : ℝ} (ha : 1 ≤ a) :
    1/a ≤ 4*(log (a+log 2)-log a) := by
  have ha' : 0 < a := by linarith
  obtain ⟨h1,h2⟩ := log_two_rng
  have h0 : 0 < a+log 2 := by linarith
  have h := log_le_sub_one_of_pos (div_pos ha' h0)
  rw [log_div ha'.ne' h0.ne'] at h
  have he : 1-a/(a+log 2) = log 2/(a+log 2) := by field_simp; ring
  have h' : log 2/(a+log 2) ≤ log (a+log 2)-log a := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc,div_le_div_iff₀ ha' h0]
  nlinarith

lemma blocks_aux (A B D : ℝ) (U : Finset G) (hA : 1 ≤ A) (hAB : A ≤ B) (hD : 0 < D)
    (t : Finset G) (F : G → G → ℂ)
    (hpos : ∀ p ∈ U, 0 < N p) (hlog : ∀ p ∈ U, A ≤ log (N p) ∧ log (N p) < B)
    (hd : ∀ P : ℝ, 1 ≤ P → A ≤ log P → log P ≤ B →
      ∀ S ⊆ U, (∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P) →
      ∑ k ∈ t, ‖∑ p ∈ S, F p k‖^2 ≤ (D/log P)^2) :
    ∑ k ∈ t, ‖∑ p ∈ U, F p k‖^2 ≤ (4*D*(log (B+1)-log A))^2 := by
  have hA' : 0 < A := by linarith
  let cost (a : ℝ) := 4*D*(log (B+1)-log a)
  have hnn {a : ℝ} (ha : A ≤ a) (hb : a ≤ B+1) : 0 ≤ cost a :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log (hA'.trans_le ha) hb))
  have step (S : Finset G) (hS : S ⊆ U) (a : ℝ)
      (ha : A ≤ a) (hb : a ≤ B+1) (hps : ∀ p ∈ S, a ≤ log (N p)) :
      ∑ k ∈ t, ‖∑ p ∈ S, F p k‖^2 ≤ (cost a)^2 := by
    induction S using Finset.strongInductionOn generalizing a with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|hne
      · simp [sq_nonneg]
      obtain ⟨p,hp,hmin⟩ := exists_min_image S (fun p => log (N p)) hne
      let b := log (N p)
      have hab : a ≤ b := hps p hp
      have hba := ha.trans hab
      have h1b := hA.trans hba
      have hb0 := hA'.trans_le hba
      have hbB : b ≤ B := (hlog p (hS hp)).2.le
      let R (p : G) := log (N p) < b+log 2
      have hd' := hd (exp b) (one_le_exp hb0.le) (by rw [log_exp]; exact hba) (by rw [log_exp]; exact hbB)
        (S.filter R) ((filter_subset _ _).trans hS) (fun z hz => by
          obtain ⟨h1z,h2z⟩ := mem_filter.mp hz
          have hz0 := hpos z (hS h1z)
          have he := exp_le_exp.mpr (le_of_lt (show log (N z) < b+log 2 from h2z))
          rw [exp_add,exp_log hz0,exp_log (by norm_num : (0:ℝ) < 2),mul_comm] at he
          exact ⟨(le_log_iff_exp_le hz0).mp (hmin z h1z),he⟩)
      rw [log_exp] at hd'
      have hn := log_pos (by norm_num : (1:ℝ) < 2)
      have hsub : S.filter (fun z => ¬R z) ⊂ S := by
        refine ⟨filter_subset _ _,fun h => (mem_filter.mp (h hp)).2 ?_⟩
        exact lt_add_of_pos_right b hn
      have hba' : A ≤ b+log 2 := by linarith
      have hbB' : b+log 2 ≤ B+1 := add_le_add hbB log_two_rng.2
      have hi := ih _ hsub (hsub.1.trans hS) _ hba' hbB'
        (fun z hz => le_of_not_gt (mem_filter.mp hz).2)
      have hsum := add_energy (a:=fun k => ∑ p ∈ S.filter R, F p k)
        (b:=fun k => ∑ p ∈ S.filter (fun p => ¬R p), F p k)
        (div_pos hD hb0).le (hnn hba' hbB') hd' hi
      simp only [sum_filter_add_sum_filter_not] at hsum
      refine hsum.trans (pow_le_pow_left₀ (add_nonneg (div_pos hD hb0).le (hnn hba' hbB')) ?_ 2)
      have hprice := mul_le_mul_of_nonneg_left (price_log h1b) hD.le
      have hmono := mul_le_mul_of_nonneg_left (log_le_log (hA'.trans_le ha) hab) hD.le
      unfold cost
      rw [div_eq_mul_one_div D b]
      linarith only [hprice,hmono]
  exact step _ Subset.rfl A le_rfl (by linarith) (fun p hp => (hlog p hp).1)

lemma sum_blocks (X L H x C : ℝ) (hs : Scales X L H)
    (hl : exp 1000000 ≤ L) (hx : 0 < x) (hc : 0 < C)
    (t : Finset G) (F : G → G → ℂ)
    (hd : ∀ P : ℝ, 1 ≤ P → Astar X ≤ log P → log P ≤ Astar X * L^60 →
      ∀ S ⊆ lastBand X L, (∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P) →
      ∑ k ∈ t, ‖∑ p ∈ S, F p k‖^2 ≤ (C*x/(log P*L^19))^2) :
    ∑ k ∈ t, ‖∑ p ∈ lastBand X L, F p k‖^2 ≤ (1000*C*x/L^13)^2 := by
  let A := Astar X
  let B := A*L^60
  let D := C*x/L^19
  have h1 : 1 ≤ L := by linarith [big hl]
  have h0 : 0 < L := by linarith
  have hA : 1 ≤ A := (one_le_pow₀ h1).trans (last_range hs (big hl)).1
  have hA' : 0 < A := by linarith
  have hAB : A ≤ B := le_mul_of_one_le_right hA'.le (one_le_pow₀ h1)
  have hD : 0 < D := by unfold D; positivity
  have he := blocks_aux A B D (lastBand X L) hA hAB hD t F
    (fun p hp => last_pos (X:=X) (L:=L) hp) (fun p hp => last_log (X:=X) (L:=L) hp)
    (fun P hP hlo hhi S hS hint => (hd P hP hlo hhi S hS hint).trans_eq (by unfold D; ring))
  refine he.trans (pow_le_pow_left₀ (mul_nonneg (by positivity)
    (sub_nonneg.mpr (log_le_log hA' (by linarith only [hAB])))) ?_ 2)
  have hu : log (B+1)-log A ≤ log 2 + 60*log L := by
    have aux {y : ℝ} (hy : 1 ≤ y) : log (y+1) ≤ log (2*y) :=
      log_le_log (by linarith) (by linarith)
    have h := aux (hA.trans hAB)
    unfold B at h ⊢
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),log_mul hA'.ne'
      (by positivity),log_pow] at h
    push_cast at h
    linarith only [h]
  have hu' : 4*(log (B+1)-log A) ≤ 1000*L^6 := by
    linarith only [hu,log_two_rng.2,log_le_sub_one_of_pos h0,h1,
      le_self_pow₀ h1 (show (6:ℕ) ≠ 0 by decide)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu' hD.le).trans_eq ?_)
  · exact le_of_eq (by ring)
  · unfold D; field_simp

end B2.Polar
end

/- Sizes -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma large_x {X L H : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L) :
    3 ≤ √X ∧ L^21 ≤ log (√X) ∧ 32*L^22 ≤ log X := by
  have hl' := large hl
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hx : 0 < X := by linarith only [hs.1]
  have hlog := (scale_limit hs.1 h0).mp hs.2.1
  have ha : 32*L^22 ≤ log X := by
    refine le_trans ?_ ((pow_le_pow_right₀ h1 (by norm_num : 23 ≤ 100000)).trans hlog)
    rw [pow_succ L 22,mul_comm (L^22)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl']) (by positivity)
  have h : L^21 ≤ L^22 := pow_le_pow_right₀ h1 (by norm_num)
  have h' : 1 ≤ L^21 := one_le_pow₀ h1
  have hb : log X ≤ X-1 := log_le_sub_one_of_pos hx
  refine ⟨le_sqrt_of_sq_le (by linarith only [h,h',ha,hb]),?_,ha⟩
  rw [log_sqrt hx.le]
  linarith only [h,h',ha]

lemma samples {X L H : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    {n : ℕ} (hr : 4*(n:ℝ) ≤ radial X L H) : 32*(n:ℝ)^2 ≤ X := by
  have h := large hl
  have h0 : 0 < L := by linarith
  have hX : 0 < X := by linarith only [hs.1]
  have h1 : X/L^26 < X := div_lt_self hX (one_lt_pow₀ (by linarith) (by norm_num))
  have hc : 1 ≤ (cut L 0.96:ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (exp_pos (L^(0.96:ℝ)))
  simpa only [div_one] using cofactor_size hs hl h1 hr zero_lt_one hc

lemma band_top {X L H : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L) :
    100*Astar X*L^60 ≤ log X := by
  have h := large hl
  have h1 : 1 ≤ L := by linarith
  have ha := last_range hs (big hl)
  have hA : 0 < Astar X := lt_of_lt_of_le zero_lt_one ((one_le_pow₀ h1).trans ha.1)
  have h4 : 100 ≤ L^4 := h.trans (le_self_pow₀ h1 (by norm_num))
  refine le_trans ?_ ha.2
  rw [show (64:ℕ) = 60+4 by decide,pow_add]
  exact (show 100*Astar X*L^60 = Astar X*(L^60*100) by ring).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hA.le)

lemma zone_scale {X L H B P x : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hb : 1 ≤ B) (hb' : B ≤ L) (hx : X/L^26 < x) (hx' : x ≤ B^2*X)
    (hp : 1 ≤ P) (hlo : Astar X ≤ log P) (hhi : log P ≤ Astar X*L^60) :
    X^(0.95:ℝ) ≤ x/P ∧ √X ≤ x/P/8 ∧ 2*(x/P) ≤ X := by
  have h := large hl
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hX : 0 < X := by linarith only [hs.1]
  have hP : 0 < P := by linarith
  have hx0 : 0 < x := (by positivity : 0 < X/L^26).trans hx
  have hlow := (large_x hs hl).2.2
  have hhigh := band_top hs hl
  have h22 : L*100 ≤ L^22 := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 22))
    rw [sq]
    exact mul_le_mul_of_nonneg_left h h0.le
  have h26 : log X - 26*log L ≤ log x := by
    have he := log_le_log (by positivity) hx.le
    rw [log_div hX.ne' (by positivity),log_pow] at he
    push_cast at he
    exact he
  have hz : 0.95*log X ≤ log (x/P) := by
    rw [log_div hx0.ne' hP.ne']
    linarith only [h26,h22,h,hhi,hhigh,hlow,log_le_sub_one_of_pos h0]
  have hp2 : 2*B^2 ≤ P := by
    have hb0 : 0 < B := by linarith
    rw [← log_le_log_iff (by positivity) hP,log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    have ha := (pow_le_pow_right₀ h1 (by norm_num : 22 ≤ 1000)).trans
      ((last_range hs (big hl)).1.trans hlo)
    linarith only [ha,h22,h,hb',log_two_rng.2,log_le_sub_one_of_pos hb0]
  refine ⟨?_,?_,?_⟩
  · rw [rpow_def_of_pos hX,mul_comm,← le_log_iff_exp_le (by positivity)]
    exact hz
  · rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt hX.le,
      log_div (by positivity) (by norm_num)]
    linarith only [hz,h,h22,hlow,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  · rw [← mul_div_assoc,div_le_iff₀ hP]
    exact (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc,mul_comm X]; exact mul_le_mul_of_nonneg_right hp2 hX.le)

end B2.Polar
end

/- Gram -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def GramBound (t S : Finset G) (Y : ℝ) :=
  ∃ w : G → ℝ, ∃ s : Finset G, S ⊆ s ∧
    (∀ z ∈ s, 0 ≤ w z) ∧ (∀ z ∈ S, 1 ≤ w z) ∧
    ∀ k ∈ t, ∑ l ∈ t, ‖∑ z ∈ s, (w z : ℂ) * phase2 z k * star (phase2 z l)‖ ≤ Y

theorem gram_bound {t S : Finset G} {Y A : ℝ} (h : GramBound t S Y) (hy : 0 ≤ Y)
    {a : G → ℂ} (ha : ∀ z ∈ S, ‖a z‖ ≤ A) :
    ∑ k ∈ t, ‖poly2 S a k‖^2 ≤ (Y * A)^2 := by
  rcases h with ⟨w, s, hSs, hw, hwone, hrow⟩
  obtain rfl | ⟨k₀, hk₀⟩ := t.eq_empty_or_nonempty
  · simp [sq_nonneg]
  let K (k l : G) : ℂ := ∑ z ∈ s, (w z : ℂ) * phase2 z k * star (phase2 z l)
  let M (k l : G) : ℝ := ‖K k l‖
  have hsym (k l : G) : M k l = M l k := by
    have he : star (K k l) = K l k := by
      unfold K
      rw [star_sum]
      apply sum_congr rfl
      intro z _
      simp only [star_mul,star_star,show star (w z : ℂ) = (w z : ℂ) by simp]
      ring
    simpa only [M, norm_star] using congrArg norm he
  have hdiag : (∑ z ∈ s, w z) = M k₀ k₀ := by
    have hp (z : G) : phase2 z k₀ * star (phase2 z k₀) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [phase2, arch, Complex.norm_exp]
    simp only [M, K, mul_assoc, hp, mul_one, ← Complex.ofReal_sum, Complex.norm_real]
    exact (Real.norm_of_nonneg (sum_nonneg hw)).symm
  have hcard : (S.card : ℝ) ≤ Y := calc
    _ = ∑ _z ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ S, w z := sum_le_sum hwone
    _ ≤ ∑ z ∈ s, w z := sum_le_sum_of_subset_of_nonneg hSs (fun z hz _ => hw z hz)
    _ = M k₀ k₀ := hdiag
    _ ≤ ∑ l ∈ t, M k₀ l := single_le_sum (fun _ _ => norm_nonneg _) hk₀
    _ ≤ Y := hrow k₀ hk₀
  have hbnd (b : G → ℂ) :
      ∑ z ∈ S, ‖∑ k ∈ t, b k * phase2 z k‖^2 ≤ Y * ∑ k ∈ t, ‖b k‖^2 := by
    let B (z : G) : ℂ := ∑ k ∈ t, b k * phase2 z k
    have hnon : 0 ≤ ∑ z ∈ s, w z * ‖B z‖^2 :=
      sum_nonneg fun z hz => mul_nonneg (hw z hz) (sq_nonneg _)
    have hcast : (∑ z ∈ s, w z * ‖B z‖^2) =
        ‖∑ z ∈ s, (w z : ℂ) * (B z * star (B z))‖ := by
      simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real]
      exact (Real.norm_of_nonneg hnon).symm
    have hexp : (∑ z ∈ s, (w z : ℂ) * (B z * star (B z))) =
        ∑ k ∈ t, ∑ l ∈ t, K k l * (b k * star (b l)) := calc
      _ = ∑ z ∈ s, ∑ k ∈ t, ∑ l ∈ t,
            ((w z : ℂ) * phase2 z k * star (phase2 z l)) * (b k * star (b l)) := by
        apply sum_congr rfl
        intro z _
        simp only [B, star_sum, star_mul]
        rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_sum, mul_sum]
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        simp only [K, sum_mul]
    have hswap : (∑ k ∈ t, ∑ l ∈ t, M k l * ‖b l‖^2) =
        ∑ k ∈ t, ∑ l ∈ t, M k l * ‖b k‖^2 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hsym l k]
    change (∑ z ∈ S, ‖B z‖^2) ≤ _
    calc
      _ ≤ ∑ z ∈ S, w z * ‖B z‖^2 := by
        exact sum_le_sum fun z hz => by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwone z hz) (sq_nonneg ‖B z‖)
      _ ≤ ∑ z ∈ s, w z * ‖B z‖^2 :=
        sum_le_sum_of_subset_of_nonneg hSs fun z hz _ => mul_nonneg (hw z hz) (sq_nonneg _)
      _ = ‖∑ k ∈ t, ∑ l ∈ t, K k l * (b k * star (b l))‖ := hcast.trans (congrArg norm hexp)
      _ ≤ ∑ k ∈ t, ∑ l ∈ t, M k l * (‖b k‖ * ‖b l‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        simpa only [norm_mul, norm_star, M] using
          (norm_sum_le t (fun l => K k l * (b k * star (b l))))
      _ ≤ ∑ k ∈ t, ∑ l ∈ t, M k l * (‖b k‖^2 + ‖b l‖^2) / 2 := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖b k‖ - ‖b l‖)]) (norm_nonneg _)
      _ = ∑ k ∈ t, (∑ l ∈ t, M k l) * ‖b k‖^2 := by
        simp only [mul_add, add_div, sum_add_distrib, ← sum_div, hswap, sum_mul]
        ring
      _ ≤ Y * ∑ k ∈ t, ‖b k‖^2 := by
        rw [mul_sum]
        exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hrow k hk) (sq_nonneg _)
  calc
    _ ≤ Y * ∑ z ∈ S, ‖a z‖^2 := duality S t phase2 a hy hbnd
    _ ≤ Y * ∑ z ∈ S, A^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => pow_le_pow_left₀ (norm_nonneg _) (ha z hz) 2) hy
    _ = Y * ((S.card : ℝ) * A^2) := by simp
    _ ≤ Y * (Y * A^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) hy
    _ = (Y * A)^2 := by ring

end B2.Polar
end

/- Damping -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def attenuation (f b : G → ℂ) :=
  Mult b ∧ (∀ u, IsUnit u → b u = f u) ∧
    ∃ a : G → ℝ, (∀ z, a z ∈ Set.Icc (0:ℝ) 1) ∧ ∀ z, b z = (a z:ℂ)*f z

lemma attenuation.refl {f : G → ℂ} (hf : Mult f) : attenuation f f :=
  ⟨hf,fun _ _ => rfl,fun _ => 1,fun _ => ⟨zero_le_one,le_rfl⟩,by simp⟩

lemma hits_units {S : Finset G} (hS : primeSet S) {u : G} (hu : IsUnit u) :
    hits S u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp,hd⟩ := mem_filter.mp h
  exact (hS.1 p hp).not_isUnit (isUnit_of_dvd_unit hd hu)

lemma attenuation.omit {f : G → ℂ} (hf : Mult f) (L : ℝ) : attenuation f (omitBand L f) := by
  refine ⟨omit_mult hf L,fun u hu => ?_,fun z => if hits (band L) z = ∅ then 1 else 0,?_,?_⟩
  · simp [omitBand,hits_units (band_primes L) hu]
  · intro z
    dsimp only
    split <;> simp
  · intro z
    by_cases h : hits (band L) z = ∅ <;> simp [h,omitBand]

lemma coprime_count {S : Finset G} (hS : primeSet S) {x y : G} (hc : IsCoprime x y) :
    (hits S (x*y)).card = (hits S x).card + (hits S y).card := by
  have h : hits S (x*y) = hits S x ∪ hits S y := by
    ext p
    simp only [hits,mem_filter,mem_union,← and_or_left]
    exact and_congr_right fun hp => (hS.1 p hp).dvd_mul
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun p hp hp' => (hS.1 p (mem_filter.mp hp).1).not_isUnit
    (hc.isUnit_of_dvd' (mem_filter.mp hp).2 (mem_filter.mp hp').2)

def soften (S : Finset G) (b : G → ℂ) (u : ℝ) (z : G) :=
  ((u ^ (hits S z).card : ℝ):ℂ)*b z

lemma attenuation.soften {S : Finset G} (hS : primeSet S) {f b : G → ℂ} (hb : attenuation f b)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : attenuation f (Polar.soften S b u) := by
  obtain ⟨hm,he,a,ha,hb⟩ := hb
  have h (z : G) : u^(hits S z).card ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hu.1 _,pow_le_one₀ hu.1 hu.2⟩
  unfold Polar.soften
  refine ⟨⟨by simp [hm.1],?_,?_⟩,?_,fun z => u^(hits S z).card*a z,?_,?_⟩
  · intro z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h z).2).trans (hm.2.1 _)
  · intro x y hx hy hc
    dsimp only
    rw [coprime_count hS hc,pow_add,Complex.ofReal_mul,hm.2.2 x y hx hy hc]
    ring
  · intro e hu
    simp [hits_units hS hu,he e hu]
  · intro z
    exact ⟨mul_nonneg (h z).1 (ha z).1,(mul_le_of_le_one_left (ha z).1 (h z).2).trans (ha z).2⟩
  · intro z
    dsimp only
    rw [Complex.ofReal_mul,hb z,mul_assoc]

def rotated {q : G} (χ : GaussianChar q) (b : G → ℂ) (k z : G) :=
  b z*gCharEval χ z*phase2 z k

lemma rotated_mult {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {b : G → ℂ} (hb : Mult b) (k : G) :
    Mult (rotated χ b k) := by
  refine ⟨by simp [rotated,hb.1],fun z => ?_,?_⟩
  · have hu : ‖phase2 z k‖ = 1 := by simp [phase2,arch,Complex.norm_exp]
    rw [rotated,norm_mul,norm_mul,hu,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_gCharEval_le_one hq χ z)).trans (hb.2.1 z)
  · intro x y hx hy h
    unfold rotated
    rw [hb.2.2 x y hx hy h,gCharEval_mul,phase2_mul hx hy]
    ring

lemma rotated_units {q : G} {χ : GaussianChar q} {f b : G → ℂ} {k : G} {j : ℕ}
    (hb : attenuation f b) (hj : ∀ u, IsUnit u → f u = g u ^ j)
    (hk : admiss q χ j k) : ∀ e, IsUnit e → rotated χ b k e = 1 := by
  intro e he
  have hn : ‖g e‖^2 = 1 := by rw [← B2S.norm_g,gnorm_unit he,Nat.cast_one]
  have hge : g e ≠ 0 := norm_ne_zero_iff.mp (by intro h; simp [h] at hn)
  have h := hk e he
  rw [zpow_add₀ hge,zpow_natCast] at h
  rw [rotated,hb.2.1 e he,hj e he,phase2_unit he,← h]
  ring

lemma rotated_loss {q : G} {χ : GaussianChar q} {f b : G → ℂ} {k : G}
    {X L D : ℝ} (hb : attenuation f b) (hd : distant χ f X L D k)
    (y v : ℝ) (hy : √X ≤ y) (hy' : y ≤ X) (hv : |v| ≤ log X) :
    20*log L-D ≤ loss y (fun z => rotated χ b k z * arch 0 (-v) z) := by
  obtain ⟨a,ha,h⟩ := hb.2.2
  refine (hd y v hy hy' hv a ha).trans_eq ?_
  congr 1
  funext z
  rw [rotated,h z,phase2]
  have he : arch k.re ((k.im:ℝ)/2-v) z =
      arch k.re ((k.im:ℝ)/2) z * arch 0 (-v) z := by
    unfold arch
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem average_co {q : G} (χ : GaussianChar q) (b : G → ℂ) (k : G) (S U : Finset G)
    {M : ℝ} (h : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖∑ z ∈ U, rotated χ (soften S b u) k z‖ ≤ M) :
    ‖∑ z ∈ U, rotated χ (co S b) k z‖ ≤ M := by
  have he (z : G) : (∫ u in (0:ℝ)..1, rotated χ (soften S b u) k z) =
      rotated χ (co S b) k z := by
    unfold rotated soften co
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_add,Complex.ofReal_natCast]
    ring
  have hint (z : G) (_hz : z ∈ U) :
      IntervalIntegrable (fun u => rotated χ (soften S b u) k z) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold rotated soften
    fun_prop
  have hi := intervalIntegral.integral_finsetSum (f:=fun z u => rotated χ (soften S b u) k z) hint
  simp_rw [he] at hi
  rw [← hi]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun u => ∑ z ∈ U, rotated χ (soften S b u) k z) (C:=M) (by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact h u ⟨hu.1.le,hu.2⟩)
  simpa using hb

end B2.Polar
end

/- Mean -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def disc (y : ℝ) := B3.ball (√y)
def zone (Z : ℝ) := (disc (2*Z)).filter (fun z => Z/8 < N z)

lemma disc_mem {y : ℝ} (hy : 0 ≤ y) {z : G} : z ∈ disc y ↔ N z ≤ y := by
  rw [disc,B3.mem_ball,N,normG,le_sqrt (norm_nonneg _) hy]

lemma zone_mem {Z : ℝ} (hz : 0 < Z) {z : G} :
    z ∈ zone Z ↔ Z/8 < N z ∧ N z ≤ 2*Z := by
  rw [zone,mem_filter,disc_mem (by positivity),and_comm]

def Halasz : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (y d : ℝ) (F : G → ℂ),
    3 ≤ y → 0 ≤ d → d ≤ log (log y) →
    Mult F → (∀ u, IsUnit u → F u = 1) →
    (∀ v : ℝ, |v| ≤ log y → d ≤ loss y (fun z => F z * arch 0 (-v) z)) →
    ‖∑ z ∈ disc y, F z‖ ≤ C*y*(1+d)*exp (-d)

lemma mean_price {y L D : ℝ} (hl : 2 ≤ L) (hd : 0 < D) (hd' : exp D ≤ L)
    (_hy : 3 ≤ y) (hyl : L^21 ≤ log y) :
    0 ≤ 20*log L-D ∧ 20*log L-D ≤ log (log y) ∧
    (1+(20*log L-D))*exp (-(20*log L-D)) ≤ 21*exp D/L^19 := by
  have hl0 : 0 < L := by linarith
  have h := log_le_log (exp_pos D) hd'
  rw [log_exp] at h
  have hy' := log_le_log (by positivity : 0 < L^21) hyl
  rw [log_pow] at hy'
  push_cast at hy'
  refine ⟨by linarith,by linarith,?_⟩
  have h1 : 1+(20*log L-D) ≤ 21*L := by linarith [log_le_sub_one_of_pos hl0]
  have h2 : exp (-(20*log L-D)) = exp D/L^20 := by
    rw [neg_sub,exp_sub,show 20*log L = (↑(20:ℕ):ℝ)*log L by norm_num,
      exp_nat_mul,exp_log hl0]
  rw [h2]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ exp D/L^20)).trans_eq ?_
  field_simp

def ballSaving (C L Z : ℝ) (F : G → ℂ) :=
  ∀ y : ℝ, Z/8 ≤ y → y ≤ 2*Z → ‖∑ z ∈ disc y, F z‖ ≤ C*Z/L^19

lemma mean_window (h : Halasz) (D : ℝ) (hd : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X L Z : ℝ}, 2 ≤ L → exp D ≤ L → 3 ≤ √X →
    L^21 ≤ log (√X) → √X ≤ Z/8 → 2*Z ≤ X →
    ∀ {q : G} {χ : GaussianChar q} {f b : G → ℂ} {k : G} {j : ℕ},
    q ≠ 0 → attenuation f b → (∀ u, IsUnit u → f u = g u ^ j) →
    admiss q χ j k → distant χ f X L D k →
    ∀ {S : Finset G}, primeSet S → ballSaving C L Z (rotated χ (co S b) k) := by
  obtain ⟨K,hK,hm⟩ := h
  refine ⟨42*K*exp D,by positivity,?_⟩
  intro X L Z hl hd' hx hlx hz hz' q χ f b k j hq hb hj hk hdist S hS y hy hy'
  have hy3 := hx.trans (hz.trans hy)
  have hy0 : 0 < y := by linarith
  have hyx := hy'.trans hz'
  have hl0 : 0 < L := by linarith
  have hly := hlx.trans (log_le_log (by linarith : 0 < √X) (hz.trans hy))
  obtain ⟨ha,ha',hprice⟩ := mean_price hl hd hd' hy3 hly
  apply average_co
  intro u hu
  have hf := attenuation.soften hS hb hu
  have he := hm y _ _ hy3 ha ha' (rotated_mult hq χ hf.1 k) (rotated_units hf hj hk)
    (fun v hv => rotated_loss hf hdist y v (hz.trans hy) hyx (hv.trans (log_le_log hy0 hyx)))
  rw [mul_assoc (K*y)] at he
  have hZ : 0 < Z := by linarith
  have hp : 0 ≤ (1+(20*log L-D))*exp (-(20*log L-D)) :=
    mul_nonneg (by linarith) (exp_pos _).le
  refine he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hy' hK.le) hprice
    hp (by positivity)).trans_eq ?_)
  ring

lemma mean_tail {C L Z : ℝ} (hC : 0 < C) (hl : 0 < L) (hz : 0 < Z)
    {F : G → ℂ} (h : ballSaving C L Z F) (r : ℝ) :
    ‖∑ z ∈ (zone Z).filter (fun z => r < N z), F z‖ ≤ 2*C*Z/L^19 := by
  let R := max (Z/8) r
  have hr : Z/8 ≤ R := le_max_left _ _
  by_cases hR : R ≤ 2*Z
  · have hR' : 0 ≤ R := by linarith
    have hsub : disc R ⊆ disc (2*Z) := fun z h =>
      (disc_mem (by positivity)).mpr (((disc_mem hR').mp h).trans hR)
    have he : (zone Z).filter (fun z => r < N z) = disc (2*Z) \ disc R := by
      ext z
      simp only [mem_filter,zone_mem hz,mem_sdiff,disc_mem hR',disc_mem (by positivity : 0 ≤ 2*Z),
        not_le,R,max_lt_iff]
      tauto
    rw [he,sum_sdiff_eq_sub hsub]
    exact (norm_sub_le _ _).trans ((add_le_add (h _ (by linarith) le_rfl) (h R hr hR)).trans_eq (by ring))
  · have he : (zone Z).filter (fun z => r < N z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨hz',hr'⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := (zone_mem hz).mp hz'
      exact hR ((max_lt_iff.mpr ⟨ha,hr'⟩).le.trans hb)
    rw [he,sum_empty,norm_zero]
    positivity

end B2.Polar
end

/- Variation -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma ordered_weight {U : Finset G} {F : G → ℂ} {M W : ℝ} (hm : 0 ≤ M)
    (hs : ‖∑ z ∈ U, F z‖ ≤ M)
    (ht : ∀ r : ℝ, ‖∑ z ∈ U.filter (fun z => r < N z), F z‖ ≤ M)
    {w : G → ℝ} (hw : ∀ z ∈ U, 0 ≤ w z ∧ w z ≤ W)
    (ho : ∀ z ∈ U, ∀ y ∈ U, N z ≤ N y → w z ≤ w y) (hW : 0 ≤ W) :
    ‖∑ z ∈ U, (w z : ℂ)*F z‖ ≤ W*M := by
  induction U using Finset.strongInductionOn generalizing w W with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp [mul_nonneg hW hm]
    obtain ⟨p,hp,hl⟩ := exists_min_image U N hne
    let V := U.filter (fun z => N p < N z)
    have hv : V ⊂ U := ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hp)).2⟩
    have hv' (r : ℝ) : ‖∑ z ∈ V.filter (fun z => r < N z), F z‖ ≤ M := by
      simpa only [V,filter_filter,max_lt_iff] using ht (max (N p) r)
    have hi := ih V hv (ht (N p)) hv' (w:=fun z => w z - w p) (W:=W-w p)
      (fun z hz => ⟨sub_nonneg.mpr (ho _ hp _ (hv.1 hz) (hl _ (hv.1 hz))),
        sub_le_sub_right (hw _ (hv.1 hz)).2 _⟩)
      (fun z hz y hy h => sub_le_sub_right (ho _ (hv.1 hz) _ (hv.1 hy) h) _)
      (sub_nonneg.mpr (hw _ hp).2)
    have he : ∑ z ∈ U, (w z : ℂ)*F z =
        (∑ z ∈ V, ((w z-w p:ℝ):ℂ)*F z) + (w p : ℂ)*∑ z ∈ U, F z := by
      rw [sum_subset hv.1,mul_sum,← sum_add_distrib]
      · exact sum_congr rfl fun z _ => by push_cast; ring
      · intro z hz hz'
        have hn : N z ≤ N p := le_of_not_gt fun h => hz' (mem_filter.mpr ⟨hz,h⟩)
        rw [le_antisymm (ho z hz p hp hn) (ho p hp z hz (hl z hz)),sub_self,
          Complex.ofReal_zero,zero_mul]
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (d:=w p*M) hi ?_).trans_eq ?_)
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw p hp).1]
      exact mul_le_mul_of_nonneg_left hs (hw p hp).1
    · ring

def ridge (a b c t : ℝ) := max 0 (b*t-c) - max 0 (a*t-c)

lemma ridge_bound {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (c : ℝ) :
    0 ≤ ridge a b c t ∧ ridge a b c t ≤ (b-a)*t := by
  have h := mul_le_mul_of_nonneg_right hab ht
  unfold ridge
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma ridge_mono {a b t s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) (hs : t ≤ s) (c : ℝ) :
    ridge a b c t ≤ ridge a b c s := by
  have h1 := mul_le_mul_of_nonneg_right hab ht
  have h2 := mul_le_mul_of_nonneg_right hab (ht.trans hs)
  have h3 := mul_le_mul_of_nonneg_left hs ha
  have h4 := mul_le_mul_of_nonneg_left hs (ha.trans hab)
  have h5 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs)
  unfold ridge
  simp only [max_def]
  split_ifs <;> linarith

lemma bump_ridge (u : ℝ) : bump u =
    ((1 - max 0 (4*u-4) + max 0 (4*u-5) : ℝ):ℂ) := by
  unfold bump
  congr 1
  simp only [max_def,min_def]
  split_ifs <;> linarith

def mov (x u : ℝ) (z : G) := phi bump (x/u) z
lemma mov_zero (x : ℝ) (z : G) : mov x 0 z = 0 := by simp [mov,phi]

def ramp (x a b d c : ℝ) (z : G) := ridge a b c (d*N z/x)

lemma mov_ramp (x a b : ℝ) (z : G) :
    mov x b z - mov x a z =
    ((ramp x a b 4 5 z - ramp x a b 4 4 z -
      (ramp x a b 8 5 z - ramp x a b 8 4 z) : ℝ):ℂ) := by
  have he (u : ℝ) : 4*(‖g z‖^2/(x/u)) = u*(4*N z/x) := by
    rw [N,normG,div_div_eq_mul_div]; ring
  have he' (u : ℝ) : 4*(‖g z‖^2/(x/u/2)) = u*(8*N z/x) := by
    rw [N,normG,div_div_eq_mul_div,div_div_eq_mul_div]; ring
  simp only [mov,phi,bump_ridge,he,he',ramp,ridge,← Complex.ofReal_sub]
  congr 1
  ring

lemma ramp_data {x P a b d : ℝ} (hx : 0 < x) (_hp : 0 < P) (_ha : 0 ≤ a)
    (hab : a ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 8) (c : ℝ) {z : G} (hz : N z ≤ 2*(x/P)) :
    0 ≤ ramp x a b d c z ∧ ramp x a b d c z ≤ 16*(b-a)/P := by
  have hn : 0 ≤ N z := by rw [N,normG]; positivity
  have h := ridge_bound hab (show 0 ≤ d*N z/x by positivity) c
  have hu : d*N z/x ≤ 16/P := by
    rw [div_le_iff₀ hx]
    exact (mul_le_mul hd' hz hn (by norm_num)).trans_eq (by ring)
  exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab)).trans_eq (by ring))⟩

lemma ramp_order {x a b d : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : 0 ≤ d) (c : ℝ) {z y : G} (h : N z ≤ N y) :
    ramp x a b d c z ≤ ramp x a b d c y := by
  have hn : 0 ≤ N z := by rw [N,normG]; positivity
  exact ridge_mono ha hab (by positivity) (by gcongr) c

lemma ramp_all {x P a b : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : 0 ≤ a) (hab : a ≤ b)
    {U : Finset G} (hu : ∀ z ∈ U, N z ≤ 2*(x/P)) {F : G → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hs : ‖∑ z ∈ U, F z‖ ≤ M)
    (ht : ∀ r : ℝ, ‖∑ z ∈ U.filter (fun z => r < N z), F z‖ ≤ M) :
    ‖∑ z ∈ U, (mov x b z - mov x a z)*F z‖ ≤ 64*(b-a)/P*M := by
  let K := 16*(b-a)/P
  let R (d c : ℝ) := ∑ z ∈ U, (ramp x a b d c z:ℂ)*F z
  have hk : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) hp.le
  have hh (d c : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 8) : ‖R d c‖ ≤ K*M :=
    ordered_weight hm hs ht (w:=ramp x a b d c)
      (fun z hz => ramp_data hx hp ha hab hd hd' c (hu z hz))
      (fun _ _ _ _ h => ramp_order hx ha hab hd c h) hk
  simp only [mov_ramp,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  change ‖R 4 5 - R 4 4 - (R 8 5 - R 8 4)‖ ≤ _
  have h4 (c) := hh 4 c (by norm_num) (by norm_num)
  have h8 (c) := hh 8 c (by norm_num) (by norm_num)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h4 5) (h4 4)))
    ((norm_sub_le _ _).trans (add_le_add (h8 5) (h8 4)))).trans_eq ?_)
  unfold K
  ring

lemma ramp_sup {x P a b : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : 0 ≤ a) (hab : a ≤ b)
    {z : G} (hz : N z ≤ 2*(x/P)) :
    ‖mov x b z - mov x a z‖ ≤ 64*(b-a)/P := by
  have h (d c : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 8) := ramp_data hx hp ha hab hd hd' c hz
  have h4 (c) := h 4 c (by norm_num) (by norm_num)
  have h8 (c) := h 8 c (by norm_num) (by norm_num)
  rw [mov_ramp,Complex.norm_real,Real.norm_eq_abs,abs_le]
  rw [show 64*(b-a)/P = 4*(16*(b-a)/P) by ring]
  constructor <;> linarith only [(h4 5).1,(h4 5).2,(h4 4).1,(h4 4).2,
    (h8 5).1,(h8 5).2,(h8 4).1,(h8 4).2]

end B2.Polar
end

/- Rest -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma movable {q : G} (χ : GaussianChar q) (b : G → ℂ) (S : Finset G)
    {x P a : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : a = 0 ∨ P ≤ a) (ha' : a ≤ 2*P)
    (k : G) :
    lastRest χ b S (x/a) k =
      ∑ z ∈ zone (x/P), mov x a z * rotated χ (co S b) k z := by
  have h (z : G) : gCharEval χ z * co S b z * phi bump (x/a) z * phase2 z k =
      mov x a z * rotated χ (co S b) k z := by unfold mov rotated; ring
  simp only [lastRest,poly2,h]
  rcases ha with rfl | ha
  · simp [mov_zero]
  have ha0 := hp.trans_le ha
  have hz := div_pos hx hp
  have hy := div_pos hx ha0
  apply sum_subset
  · intro z h
    obtain ⟨h1,h2⟩ := (ring_iff hy).mp h
    rw [zone_mem hz,N,normG]
    have h3 := div_le_div_of_nonneg_left hx.le ha0 ha'
    have h4 := div_le_div_of_nonneg_left hx.le hp ha
    rw [show x/(2*P) = x/P/2 by ring] at h3
    constructor <;> linarith
  · intro z _ h
    rw [mov,phi_zero hy cutoff (mt (ring_iff hy).mpr h),zero_mul]

lemma movable_diff {q : G} (χ : GaussianChar q) (b : G → ℂ) (S : Finset G)
    {x P a u : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : a = 0 ∨ P ≤ a) (hu : P ≤ u)
    (hu' : u ≤ 2*P) (hau : a ≤ u) (k : G) :
    lastRest χ b S (x/u) k - lastRest χ b S (x/a) k =
      ∑ z ∈ zone (x/P), (mov x u z - mov x a z)*rotated χ (co S b) k z := by
  rw [movable χ b S hx hp (.inr hu) hu',movable χ b S hx hp ha (hau.trans hu'),
    ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => (sub_mul _ _ _).symm

def LatticeEnergy (K Z : ℝ) (t : Finset G) :=
  ∀ {a : G → ℂ} {A : ℝ}, (∀ z ∈ zone Z, ‖a z‖ ≤ A) →
    ∑ k ∈ t, ‖poly2 (zone Z) a k‖^2 ≤ (K*Z*A)^2

lemma rest_square {q : G} (hq : q ≠ 0) (χ : GaussianChar q)
    {b : G → ℂ} (hb : Mult b) (S : Finset G)
    {x P a u K : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : a = 0 ∨ P ≤ a) (hu : P ≤ u)
    (hu' : u ≤ 2*P) (hau : a ≤ u) {t : Finset G} (he : LatticeEnergy K (x/P) t) :
    ∑ k ∈ t, ‖lastRest χ b S (x/u) k - lastRest χ b S (x/a) k‖^2 ≤
      (64*K*x/P^2*(u-a))^2 := by
  let d (z : G) := (mov x u z - mov x a z) * (co S b z * gCharEval χ z)
  have hz := div_pos hx hp
  have ha0 : 0 ≤ a := ha.elim (fun h => h.ge) (fun h => hp.le.trans h)
  have hd (z : G) (hz' : z ∈ zone (x/P)) : ‖d z‖ ≤ 64*(u-a)/P := by
    have hb' := (mul_le_of_le_one_right (norm_nonneg (co S b z))
      (norm_gCharEval_le_one hq χ z)).trans (B3.co_le S hb z)
    unfold d
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans
      (ramp_sup hx hp ha0 hau ((zone_mem hz).mp hz').2)
  have heq (k : G) : lastRest χ b S (x/u) k - lastRest χ b S (x/a) k =
      poly2 (zone (x/P)) d k := by
    rw [movable_diff χ b S hx hp ha hu hu' hau,poly2]
    exact sum_congr rfl fun z _ => by unfold d rotated; ring
  simp_rw [heq]
  exact (he hd).trans_eq (by ring)

lemma rest_point {q : G} {χ : GaussianChar q} {b : G → ℂ} {S : Finset G}
    {x P a u C L : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : a = 0 ∨ P ≤ a) (hu : P ≤ u)
    (hu' : u ≤ 2*P) (hau : a ≤ u) (hc : 0 < C) (hl : 0 < L) {k : G}
    (hs : ballSaving C L (x/P) (rotated χ (co S b) k)) :
    ‖lastRest χ b S (x/u) k - lastRest χ b S (x/a) k‖ ≤
      128*C*x/P^2*(u-a)/L^19 := by
  have hz := div_pos hx hp
  have ha0 : 0 ≤ a := ha.elim (fun h => h.ge) (fun h => hp.le.trans h)
  have h' := mean_tail hc hl hz hs
  have he : (zone (x/P)).filter (fun z => 0 < N z) = zone (x/P) :=
    filter_true_of_mem fun z h => (by linarith [(zone_mem hz).mp h] : 0 < N z)
  have h0 := h' 0
  rw [he] at h0
  rw [movable_diff χ b S hx hp ha hu hu' hau]
  refine (ramp_all hx hp ha0 hau (fun _ hz' => ((zone_mem hz).mp hz').2)
    (by positivity) h0 h').trans_eq ?_
  ring

lemma rest_small {q : G} (hq : q ≠ 0) {χ : GaussianChar q} {b : G → ℂ} (hb : Mult b)
    {S : Finset G} {x P a u K C L : ℝ} (hx : 0 < x) (hp : 0 < P) (ha : a = 0 ∨ P ≤ a)
    (hu : P ≤ u) (hu' : u ≤ 2*P) (hau : a ≤ u) (hc : 0 < C) (hk : 0 < K) (hl : 0 < L)
    {t : Finset G} (he : LatticeEnergy K (x/P) t)
    (hs : ∀ k ∈ t, ballSaving C L (x/P) (rotated χ (co S b) k)) :
    SmallRest L ((64*K+128*C)*x/P^2*(u-a)) t
      (fun k => lastRest χ b S (x/u) k - lastRest χ b S (x/a) k) := by
  have h (v : ℝ) (hv : v ≤ 64*K+128*C) : v*x/P^2*(u-a) ≤ (64*K+128*C)*x/P^2*(u-a) := by
    have h' := sub_nonneg.mpr hau
    gcongr
  constructor
  · have h' := sub_nonneg.mpr hau
    exact (rest_square hq χ hb S hx hp ha hu hu' hau he).trans
      (pow_le_pow_left₀ (by positivity) (h _ (by linarith)) _)
  · intro k hkt
    exact (rest_point hx hp ha hu hu' hau hc hl (hs k hkt)).trans
      (div_le_div_of_nonneg_right (h _ (by linarith)) (by positivity))

end B2.Polar
end

/- Assemble -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def coherent (t : Finset G) :=
  ∀ k ∈ t, ∀ l ∈ t, ∀ e : G, IsUnit e → phase2 e k = phase2 e l

lemma coherent_of_admiss {q : G} {χ : GaussianChar q} {j : ℕ} {t : Finset G}
    (had : ∀ k ∈ t, admiss q χ j k) : coherent t := by
  intro k hk l hl e he
  have hn : ‖g e‖^2 = 1 := by rw [← B2S.norm_g,gnorm_unit he,Nat.cast_one]
  have hge : g e ≠ 0 := norm_ne_zero_iff.mp (by intro h; simp [h] at hn)
  have hu (i : G) (hi : i ∈ t) : gCharEval χ e * g e ^ j * phase2 e i = 1 := by
    have h := had i hi e he
    rw [zpow_add₀ hge,zpow_natCast,← mul_assoc] at h
    rw [phase2_unit he]
    exact h
  have hne : gCharEval χ e * g e ^ j ≠ 0 := left_ne_zero_of_mul_eq_one (hu k hk)
  exact mul_left_cancel₀ hne ((hu k hk).trans (hu l hl).symm)

def PrimeRows : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ ∀ {X P : ℝ}, X₀ ≤ log X → 1 ≤ P →
    Astar X ≤ log P → log P ≤ log X →
    ∀ {n : ℕ}, 0 < n → 32*(n:ℝ)^2 ≤ X →
    ∀ {t S : Finset G}, t ⊆ rect n → (t.card:ℝ) ≤ exp ((log X)^(0.11:ℝ)) →
    coherent t → (∀ p ∈ S, IsPrimaryPrime p ∧ P ≤ N p ∧ N p ≤ 2*P) →
    GramBound t S (C*P/log P)

def LatticeSparse : Prop :=
  ∃ K X₀ : ℝ, 0 < K ∧ ∀ {X Z : ℝ}, X₀ ≤ log X → X^(0.95:ℝ) ≤ Z → 2*Z ≤ X →
    ∀ {n : ℕ}, 0 < n → 32*(n:ℝ)^2 ≤ X →
    ∀ {t : Finset G}, t ⊆ rect n → (t.card:ℝ) ≤ X^(0.004:ℝ) → LatticeEnergy K Z t

lemma last_part {X L H x C K J D : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hx : X/L^26 < x) (hc : 0 < C) (hk : 0 < K) (hj : 0 < J)
    {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {b : G → ℂ} (hb : Mult b)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ X)
    {t : Finset G} (ht : t ⊆ rect n)
    (hgram : ∀ P : ℝ, 1 ≤ P → Astar X ≤ log P → log P ≤ log X →
      ∀ u ⊆ t, (u.card:ℝ) ≤ exp ((log X)^(0.11:ℝ)) →
      ∀ S ⊆ lastBand X L, (∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P) → GramBound u S (J*P/log P))
    (hrest : ∀ P : ℝ, 1 ≤ P → Astar X ≤ log P → log P ≤ Astar X*L^60 →
      LatticeEnergy K (x/P) t ∧
      ∀ k ∈ t, ballSaving C L (x/P) (rotated χ (co (lastBand X L) b) k))
    (hD : D = √(1+J^2)*2*(64*K+128*C)) :
    ∑ k ∈ t, ‖lastPoly χ b (lastBand X L) x k‖^2 ≤ (1000*D*x/L^13)^2 := by
  have h0 := (exp_pos _).trans_le hl
  have hX : 0 < X := by linarith only [hs.1]
  have hx' : 0 < x := (by positivity : 0 < X/L^26).trans hx
  let S := lastBand X L
  let a (p : G) := gCharEval χ p * b p
  let F (u : ℝ) := lastRest χ b S (x/u)
  have hF (k : G) : F 0 k = 0 := by simp [F,lastRest,poly2,phi]
  unfold lastPoly
  apply sum_blocks X L H x D hs hl hx' (by rw [hD]; positivity) t
    (fun p k => a p * phase2 p k * F (N p) k)
  intro P hp hlo hhi U hU hw
  have hp0 := zero_lt_one.trans_le hp
  have hup : log P ≤ log X := by
    have h := band_top hs hl
    have hn := log_nonneg hp
    linarith only [hhi,h,hn]
  have hS := (last_primes X L).1
  have hU' : primeSet U := ⟨fun z hz => hS.1 z (hU hz),
    fun z hz w hw => hS.2 z (hU hz) w (hU hw)⟩
  have ha (p : G) (_ : p ∈ U) : ‖a p‖ ≤ 1 := by
    unfold a
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_gCharEval_le_one hq χ p)).trans (hb.2.1 p)
  have hu (V : Finset G) (hv : V ⊆ U) : UltraPrime X P J t V a := by
    intro u hu hc'
    have h := hgram P hp hlo hup u hu hc' V (hv.trans hU) (fun z hz => hw z (hv hz))
    have ht := log_nonneg hp
    simpa only [mul_one] using gram_bound h (by positivity) (fun z hz => ha z (hv hz))
  obtain ⟨he,hb'⟩ := hrest P hp hlo hhi
  have h := abel_product hs hl hp hlo hup hU' hw ha hn hn' ht hu hF
    (Y:=(64*K+128*C)*x/P^2) (by positivity)
    (fun p hp' v hv hv' => rest_small hq hb hx' hp0 hv (hw p hp').1 (hw p hp').2 hv' hc hk h0 he hb')
  refine h.trans_eq ?_
  rw [hD]
  field_simp

lemma energy_diff {t : Finset G} {a b : G → ℂ} {Y : ℝ} (hy : 0 ≤ Y)
    (ha : ∑ k ∈ t, ‖a k‖^2 ≤ Y^2) (hb : ∑ k ∈ t, ‖b k‖^2 ≤ Y^2) :
    ∑ k ∈ t, ‖a k - b k‖^2 ≤ (Y+Y)^2 := by
  simp only [sub_eq_add_neg]
  exact add_energy (a:=a) (b:=fun k => -b k) hy hy ha (by simpa only [norm_neg] using hb)

theorem last_of_estimates (prime : PrimeRows) (lat : LatticeSparse) (h : Halasz) : LastBound := by
  intro B D hB hD
  obtain ⟨J,U,hJ,hp⟩ := prime
  obtain ⟨K,V,hK,he⟩ := lat
  obtain ⟨C,hC,hm⟩ := mean_window h D hD
  let A := √(1+J^2)*2*(64*K+128*C)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2000*A,max (exp 1000000) (max B (max (exp D) (max U V))),by positivity,
    le_trans (by linarith [add_one_le_exp 1000000]) (le_max_left _ _),?_⟩
  intro X L H x f j q χ n hs hf _ hju hL hx hx' hq _ hn hn' t ht hcard had hd
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  obtain ⟨hB',hUV⟩ := max_le_iff.mp hl'
  obtain ⟨hD',hUV⟩ := max_le_iff.mp hUV
  obtain ⟨hu,hv⟩ := max_le_iff.mp hUV
  have h0 := (exp_pos _).trans_le hl
  have h1 := large hl
  have hX : 0 < X := by linarith only [hs.1]
  have hx0 : 0 < x := (by positivity : 0 < X/L^26).trans hx
  have hxl : L ≤ log X :=
    (le_self_pow₀ (by linarith : 1 ≤ L) (by norm_num : (100000:ℕ) ≠ 0)).trans
      ((scale_limit hs.1 h0).mp hs.2.1)
  have hnX := samples hs hl hn'
  have hqn := nzN (by linarith only [hq] : 0 < N q)
  have hcoh := coherent_of_admiss had
  obtain ⟨hsq,hsq',_⟩ := large_x hs hl
  have main (b : G → ℂ) (hb : attenuation f b) :
      ∑ k ∈ t, ‖lastPoly χ b (lastBand X L) x k‖^2 ≤ (1000*A*x/L^13)^2 := by
    apply last_part hs hl hx hC hK hJ hqn χ hb.1 hn hnX ht _ _ rfl
    · intro P hp' hlo hhi u hu' hcount S hS hblock
      exact hp (hu.trans hxl) hp' hlo hhi hn hnX (hu'.trans ht) hcount
        (fun k hk l hl => hcoh k (hu' hk) l (hu' hl)) fun p hps =>
          ⟨(mem_gPrimaryPrimes.mp (mem_filter.mp (hS hps)).1).1,hblock p hps⟩
    · intro P hp' hlo hhi
      obtain ⟨hz,hz',hz''⟩ := zone_scale hs hl hB hB' hx hx' hp' hlo hhi
      refine ⟨he (hv.trans hxl) hz hz'' hn hnX ht hcard,fun k hk => ?_⟩
      exact hm (by linarith only [h1]) hD' hsq hsq' hz' hz'' hqn hb hju
        (had k hk) (hd k hk) (last_primes X L).1
  have hfin := energy_diff (a:=lastPoly χ f (lastBand X L) x)
    (b:=lastPoly χ (omitBand L f) (lastBand X L) x) (Y:=1000*A*x/L^13)
    (by positivity) (main _ (attenuation.refl hf)) (main _ (attenuation.omit hf L))
  exact hfin.trans_eq (by ring)

end B2.Polar
end

