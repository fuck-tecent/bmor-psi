import Conjectures.Goldbach.Ogp04BoxesMain.Amplification

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma next_high {R : ℝ} (hr : exp 1000000 ≤ R) : exp 1000000 ≤ R^100 :=
  hr.trans (le_self_pow₀ (by linarith [large hr]) (by norm_num))

lemma scale_limit {X R : ℝ} (hx : 3 ≤ X) (hr : 0 < R) :
    R ≤ log X^(1/100000:ℝ) ↔ R^100000 ≤ log X := by
  have hX : 0 ≤ log X := Real.log_nonneg (by linarith)
  rw [← rpow_le_rpow_iff hr.le (by positivity) (by norm_num : (0:ℝ) < (↑(100000:ℕ):ℝ)),
    rpow_natCast,rpow_natCast,← rpow_mul_natCast hX]
  norm_num

lemma artificial_scales {X R : ℝ} (hx : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : R^100000 ≤ log X) : Scales X R X := by
  have h0 := (exp_pos _).trans_le hr
  have h1 : 1 ≤ R := by linarith [large hr]
  refine ⟨hx,(scale_limit hx h0).mpr hrx,?_,le_rfl⟩
  rw [← le_log_iff_exp_le (by linarith : 0 < X)]
  exact (rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.995:ℝ) ≤ (↑(100000:ℕ):ℝ))).trans
    (by rw [rpow_natCast]; exact hrx)

lemma enough_room {X R x L : ℝ} (hx : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : R^100000 ≤ log X) (hl : 0 < L) (hlr : L ≤ R) (h : X/L^26 < x)
    {i : ℕ} (hi : (short R i).Nonempty) : 1 ≤ x/start R i := by
  have hX : 0 < X := by linarith
  have h0 := (exp_pos _).trans_le hr
  have h1 := large hr
  have h2 : 1 ≤ R := by linarith
  have he : 28*R ≤ log X := by
    refine le_trans ?_ ((pow_le_pow_right₀ h2 (by norm_num : 2 ≤ 100000)).trans hrx)
    nlinarith
  rw [one_le_div (show 0 < start R i from exp_pos _)]
  refine le_trans ?_ h.le
  rw [← log_le_log_iff (show 0 < start R i from exp_pos _) (by positivity),
    log_div hX.ne' (by positivity),log_pow]
  push_cast
  linarith [(start_log hr hi).2,log_le_self hl.le]

lemma noisy_card {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {R X : ℝ} (hr : exp 1000000 ≤ R) (hx : 3 ≤ X) (hl : R^100000 ≤ log X)
    (hu : log X ≤ R^10000000) {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ X)
    {t : Finset G} (ht : t ⊆ rect n) (ht' : ∀ k ∈ t, noisy χ f R k) :
    (t.card:ℝ) ≤ X^(0.004:ℝ) := by
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ R := by linarith [large hr]
  have hlo := (pow_le_pow_right₀ h1 (by norm_num : 4 ≤ 100000)).trans hl
  have hw (w : G) (hw : w ∈ ({1}:Finset G)) : shell 1 w := by
    rw [mem_singleton] at hw
    norm_num [shell,hw]
  have he := amplified hq χ hf hr hlo hu hX le_rfl hw
    (b:=fun _ => 1) (by intro w _; norm_num) hn (by simpa using hn') ht ht'
  have hp (k : G) : phase2 1 k = 1 := by
    simp [phase2,arch,N,Zsqrtd.norm_one]
  simp only [poly2,sum_singleton,hp,one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  refine he.trans ((div_le_self (sq_nonneg _) (one_le_pow₀ h1)).trans ?_)
  unfold toll
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,log_rpow hX]
  push_cast
  have hlog : 0 ≤ log X := log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_right (rate_bound (next_high hr)).2 hlog]

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma jump_block {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f a : G → ℂ} (hf : Mult f)
    (ha : Mult a) {X R L x : ℝ} (hX : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : (R^100)^100000 ≤ log X) (hl : 0 < L) (hlr : L ≤ R) (hx : X/L^26 < x)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) (ht'' : ∀ k ∈ t, ¬ noisy χ a (R^100) k)
    {i : ℕ} (hi : i ∈ blocks (R^100)) :
    ∑ k ∈ t, ‖primeA χ a (R^100) i k * restA χ a (R^100) (x/start (R^100) i) k‖^2 ≤
      x^2/R^4900 := by
  rcases (short (R^100) i).eq_empty_or_nonempty with he|hs
  · simp only [primeA,poly2,he,sum_empty,zero_mul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  let S := R^100
  let Q := start S i
  have hQ : 0 < Q := exp_pos _
  have h1 : 1 ≤ R := by linarith [large hr]
  have hR := (exp_pos _).trans_le hr
  have hy : 1 ≤ x/Q := enough_room hX (next_high hr) hrx hl
    (hlr.trans (le_self_pow₀ h1 (by norm_num))) hx hs
  have hW (w : G) (hw : w ∈ ringSet (x/Q)) : shell (x/Q) w := (mem_filter.mp hw).2
  have hb (w : G) (_ : w ∈ ringSet (x/Q)) : ‖rest χ a S (x/Q) w‖ ≤ 2 := by
    rw [rest,norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_gCharEval_le_one hq χ w)).trans (co_le _ ha w))).trans (phi_norm _ _)
  have hc := amplified hq χ hf hr (jump_log hr hs).1 (jump_log hr hs).2 hQ hy hW hb hn
    (by rw [div_mul_cancel₀ _ hQ.ne']; exact hn') ht ht'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc (sq_nonneg (Q / toll S Q))).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hp' : ‖primeA χ a S i k‖ ≤ Q / toll S Q :=
      le_of_not_gt (fun h' => ht'' k hk ⟨i,hi,h'⟩)
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp' _) (sq_nonneg _)
  · have hT := toll_pos (R^100) Q
    unfold S
    field_simp
    exact mul_comm _ _

lemma jump_model {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f a : G → ℂ} (hf : Mult f)
    (ha : Mult a) {X R L x : ℝ} (hX : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : (R^100)^100000 ≤ log X) (hl : 0 < L) (hlr : L ≤ R) (hx : X/L^26 < x)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) (ht'' : ∀ k ∈ t, ¬ noisy χ a (R^100) k) :
    ∑ k ∈ t, ‖poly2 (support x (R^100)) (model χ a (R^100) x) k‖^2 ≤ x^2/R^1300 := by
  have hr' := next_high hr
  have h2 : 2 ≤ R^100 := by linarith [large hr']
  have hX' : 0 < X := by linarith
  have hR := (exp_pos _).trans_le hr
  have hx' := (show 0 < X/L^26 by positivity).trans hx
  let S := R^100
  let F i k := primeA χ a S i k * restA χ a S (x/start S i) k
  have h (k : G) :
      ‖poly2 (support x S) (model χ a S x) k‖^2 ≤
        ((blocks S).card:ℝ)*∑ i ∈ blocks S, ‖F i k‖^2 := by
    rw [model_product χ a hx' h2]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans sq_sum_le_card_mul_sum_sq
  refine (sum_le_sum (s:=t) fun k _ => h k).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun _ hi =>
    jump_block hq χ hf ha hX hr hrx hl hlr hx hn hn' ht ht' ht'' hi) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (blocks_simple hr') 2) (by positivity : 0 ≤ x^2/R^4900)).trans_eq ?_
  rw [← pow_mul,← pow_mul,show R^4900 = R^3600*R^1300 from pow_add R 3600 1300]
  field_simp

lemma jump_cf {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f a : G → ℂ} (hf : Mult f)
    (ha : Mult a) {X R L x : ℝ} (hX : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : (R^100)^100000 ≤ log X) (hl : 0 < L) (hlr : L ≤ R) (hx : X/L^26 < x)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) (ht'' : ∀ k ∈ t, ¬ noisy χ a (R^100) k) :
    ∑ k ∈ t, ‖poly2 (support x (R^100)) (cf χ a bump x) k‖^2 ≤ 11000000000*x^2/R^91 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := by nlinarith only [h1,hn']
  have hR := (exp_pos _).trans_le hr
  have h2 : 1 ≤ R := by linarith [large hr]
  have he := error_energy hq χ ha (next_high hr) hx1 hn hn' ht
  have hm := jump_model hq χ hf ha hX hr hrx hl hlr hx hn hn' ht ht' ht''
  let A := poly2 (support x (R^100)) (cf χ a bump x)
  let B := poly2 (support x (R^100)) (model χ a (R^100) x)
  have h (k : G) : ‖A k‖^2 ≤ 2*(‖A k-B k‖^2+‖B k‖^2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (A k) (B k)) 2
    nlinarith only [h1,sq_nonneg (‖A k-B k‖ - ‖B k‖)]
  refine (sum_le_sum (s:=t) fun k _ => h k).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add he hm) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← pow_mul]
  have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5040000000*x^2)
    (by positivity) (pow_le_pow_right₀ h2 (by norm_num : 91 ≤ 100*26))
  have h4 := div_le_div_of_nonneg_left (sq_nonneg x)
    (by positivity) (pow_le_pow_right₀ h2 (by norm_num : 91 ≤ 1300))
  refine (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx' : 0 < x := by linarith
  field_simp
  norm_num

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def omitBand (L : ℝ) (f : G → ℂ) (z : G) :=
  if hits (band L) z = ∅ then f z else 0

lemma omit_mult {f : G → ℂ} (hf : Mult f) (L : ℝ) : Mult (omitBand L f) := by
  refine ⟨by simp [omitBand,hf.1],fun z => ?_,?_⟩
  · unfold omitBand
    split
    · exact hf.2.1 _
    · norm_num
  intro x y hx hy hxy
  have hh : hits (band L) (x*y) = hits (band L) x ∪ hits (band L) y := by
    ext p
    simp only [hits,mem_filter,mem_union,← and_or_left]
    exact and_congr_right fun hp => ((band_primes L).1 _ hp).dvd_mul
  simp only [omitBand,hh,union_eq_empty,hf.2.2 _ _ hx hy hxy]
  split_ifs <;> simp_all

lemma higher_prime {R L : ℝ} (hr : exp 1000000 ≤ R) (hl : 2 ≤ L) (hlr : L ≤ R)
    {p : G} (hp : p ∈ band (R^100)) : hits (band L) p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  apply primaryPrime_not_dvd_of_ne (band_data hq).1 (band_data hp).1 _ hd
  intro he
  subst q
  have h1 : 1 ≤ L := by linarith
  have hh := large hr
  have h2 : 2 ≤ R^100 := by linarith [large (next_high hr)]
  have hle : L^(0.96:ℝ) ≤ L := by
    simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.96:ℝ) ≤ 1)
  have hu := (log_le_log (npos (band_data hq).1.2.ne_zero) (band_data hq).2.2).trans
    (cut_log h1 (by norm_num : (0:ℝ) ≤ 0.96)).2
  have hmem : p ∈ short (R^100) (bucket (R^100) p) := mem_filter.mpr ⟨hp,rfl⟩
  have hh' := (jump_log hr ⟨p,hmem⟩).1.trans
    (log_le_log (exp_pos _) (short_size h2 hmem).1)
  have h3 := pow_le_pow_right₀ (by linarith : 1 ≤ R) (by norm_num : 2 ≤ 4)
  nlinarith only [hh,hlr,hle,hu,hh',h3]

lemma noisy_omit {q : G} (χ : GaussianChar q) (f : G → ℂ)
    {R L : ℝ} (hr : exp 1000000 ≤ R) (hl : 2 ≤ L) (hlr : L ≤ R) (k : G) :
    noisy χ (omitBand L f) (R^100) k ↔ noisy χ f (R^100) k := by
  have he (i : ℕ) : primeA χ (omitBand L f) (R^100) i k = primeA χ f (R^100) i k := by
    refine sum_congr rfl fun p hp => ?_
    simp [omitBand,higher_prime hr hl hlr (mem_filter.mp hp).1]
  simp only [noisy,spike,he]

def missed (x L S : ℝ) := (support x L).filter (fun z => hits (band S) z = ∅)

lemma switch_id {q : G} (χ : GaussianChar q) (f : G → ℂ) {x : ℝ}
    (hx : 0 < x) (L S : ℝ) (k : G) :
    poly2 (support x L) (cf χ f bump x) k =
      poly2 (support x S) (cf χ f bump x) k -
      poly2 (support x S) (cf χ (omitBand L f) bump x) k +
      poly2 (missed x L S) (cf χ f bump x) k := by
  let p (z : G) := hits (band L) z ≠ ∅
  let r (z : G) := hits (band S) z ≠ ∅
  have hs : (support x L).filter r = (support x S).filter p := by
    ext z
    simp only [mem_filter,support_iff hx,p,r]
    tauto
  have hm : (support x L).filter (fun z => ¬ r z) = missed x L S := by
    simp [r,missed]
  unfold poly2
  rw [← sum_filter_add_sum_filter_not (support x L) r,hs,hm,← sum_sub_distrib]
  refine congrArg (fun w : ℂ => w + ∑ z ∈ missed x L S, cf χ f bump x z * phase2 z k) ?_
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : hits (band L) z = ∅ <;> simp [he,cf,omitBand]

lemma missed_energy {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X B R L x : ℝ} (hX : 3 ≤ X) (hB : 1 ≤ B) (hr : exp 1000000 ≤ R)
    (hx : 1 ≤ x) (hbx : x ≤ B^2*X)
    (hs : ((rough (band (R^100)) (2*B*√X)).card:ℝ) ≤ B2S.cost (2*B)*X*(2*(R^100)^(-0.91:ℝ)))
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x)
    {t : Finset G} (ht : t ⊆ rect n) :
    ∑ k ∈ t, ‖poly2 (missed x L (R^100)) (cf χ f bump x) k‖^2 ≤
      192000*B2S.cost (2*B)*X*x/R^91 := by
  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := by linarith
  have hR := (exp_pos _).trans_le hr
  have hx' : 0 < x := by linarith
  let s := missed x L (R^100)
  have hsub : s ⊆ rough (band (R^100)) (2*B*√X) := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨B3.mem_ball.mpr ?_,he⟩
    refine (shell_size hx' ((support_iff hx').mp hz).1).2.2.trans ?_
    have hl := sqrt_le_sqrt hbx
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hB0.le] at hl
    rw [mul_assoc]
    gcongr
  have he := hybrid_rect hx (s:=s) (fun _ hz => ((support_iff hx').mp
    (mem_filter.mp hz).1).1) hn hn' ht (cf χ f bump x)
  have hsum := sum_le_card_nsmul s (fun z => ‖cf χ f bump x z‖^2) (2^2:ℝ)
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (cf_norm hq χ hf cutoff z) _)
  rw [nsmul_eq_mul] at hsum
  refine he.trans ((mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans hs)
      (sq_nonneg _))) (by positivity)).trans_eq ?_)
  rw [← rpow_natCast_mul hR.le,
    show (↑(100:ℕ):ℝ)*(-0.91) = -(↑(91:ℕ):ℝ) by norm_num,rpow_neg hR.le,rpow_natCast]
  ring

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def errC (B : ℝ) := 100000000000 + 1000000*B2S.cost (2*B)
lemma errC_pos {B : ℝ} (hb : 1 ≤ B) : 0 < errC B := by
  have he := B2S.cost_pos (by linarith : 1 ≤ 2*B)
  unfold errC
  positivity

def wt2 {q : G} (χ : GaussianChar q) (f : G → ℂ) (x L : ℝ) (k : G) :=
  ‖poly2 (support x L) (cf χ f bump x) k‖^2

def sieveAt (X B S : ℝ) :=
  ((rough (band S) (2*B*√X)).card:ℝ) ≤ B2S.cost (2*B)*X*(2*S^(-0.91:ℝ))

lemma sum3 (U V W : ℂ) : ‖U-V+W‖^2 ≤ 4*(‖U‖^2+‖V‖^2+‖W‖^2) := by
  have h := (norm_add_le (U-V) W).trans (add_le_add_left (norm_sub_le U V) _)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h1,sq_nonneg (‖U‖-‖V‖),sq_nonneg (‖U‖+‖V‖-‖W‖),sq_nonneg ‖W‖]

lemma discard_arith {X B R L x : ℝ} (hB : 1 ≤ B) (hX : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hl : 2 ≤ L) (hlr : L ≤ R) (hx : X/L^26 < x) :
    4*(11000000000*x^2/R^91 + 11000000000*x^2/R^91 +
      192000*B2S.cost (2*B)*X*x/R^91) ≤ errC B*x^2/R^65 := by
  have hR := (exp_pos _).trans_le hr
  have h1 : 1 ≤ R := by linarith
  have hL : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hx0 := (by positivity : 0 < X/L^26).trans hx
  have hC := B2S.cost_pos (by linarith : 1 ≤ 2*B)
  have hx1 : X ≤ x*R^26 := ((div_lt_iff₀ (by positivity : 0 < L^26)).mp hx).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlr 26) hx0.le)
  have hu := mul_le_mul_of_nonneg_right hx1
    (by positivity : 0 ≤ B2S.cost (2*B)*x)
  have hv := le_mul_of_one_le_right (sq_nonneg x) (one_le_pow₀ h1 (n:=26))
  unfold errC
  rw [← add_div,← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show R^91 = R^26*R^65 from pow_add R 26 65,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hu,hv,sq_nonneg x,show 0 ≤ B2S.cost (2*B)*x^2*R^26 by positivity]

lemma discard {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X B R L x : ℝ} (hB : 1 ≤ B) (hX : 3 ≤ X) (hr : exp 1000000 ≤ R)
    (hrx : (R^100)^100000 ≤ log X) (hl : 2 ≤ L) (hlr : L ≤ R) (hx : X/L^26 < x)
    (hbx : x ≤ B^2*X) (hs : sieveAt X B (R^100))
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) (ht'' : ∀ k ∈ t, ¬ noisy χ f (R^100) k) :
    ∑ k ∈ t, wt2 χ f x L k ≤ errC B*x^2/R^65 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := by nlinarith only [h1,hn']
  have hL : 0 < L := by linarith
  have ha := jump_cf hq χ hf hf hX hr hrx hL hlr hx hn hn' ht ht' ht''
  have hb := jump_cf hq χ hf (omit_mult hf L) hX hr hrx hL hlr hx hn hn' ht ht'
    (fun k hk h => ht'' k hk ((noisy_omit χ f hr hl hlr k).mp h))
  have hc := missed_energy (L:=L) hq χ hf hX hB hr hx1 hbx hs hn hn' ht
  unfold wt2
  simp_rw [switch_id χ f (by linarith only [hx1] : 0 < x) L (R^100)]
  refine (sum_le_sum (s:=t) fun _ _ => sum3 _ _ _).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num :
    (0:ℝ) ≤ 4)).trans (discard_arith hB hX hr hl hlr hx)

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma next_grows {R : ℝ} (hr : exp 1000000 ≤ R) : R+1 ≤ R^100 := by
  have h := large hr
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by norm_num : 2 ≤ 100))
  nlinarith

lemma step_cost {R B : ℝ} (hr : exp 1000000 ≤ R) (hb : 1 ≤ B) (x : ℝ) :
    2*errC B*x^2/(R^100)^65 + errC B*x^2/R^65 ≤ 2*errC B*x^2/R^65 := by
  have hc := errC_pos hb
  have h := large hr
  have h0 : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have h2 : 2*R^65 ≤ (R^100)^65 := by
    rw [← pow_mul]
    refine le_trans ?_ (pow_le_pow_right₀ h1 (by norm_num : 66 ≤ 100*65))
    rw [pow_succ' R 65]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
  refine (add_le_add_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2*errC B*x^2) (by positivity) h2) _).trans_eq ?_
  ring

theorem descend {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X B L x : ℝ} (hB : 1 ≤ B) (hX : 3 ≤ X)
    (hl : 2 ≤ L) (hx : X/L^26 < x) (hbx : x ≤ B^2*X)
    (hs : ∀ S : ℝ, L ≤ S → S^100000 ≤ log X → sieveAt X B S)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) (hnX : 32*(n:ℝ)^2 ≤ X)
    (m : ℕ) {R : ℝ} (hr : exp 1000000 ≤ R) (hlr : L ≤ R) (hrx : R^100000 ≤ log X)
    (hm : log X ≤ R + m) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) :
    ∃ u ⊆ t, (u.card:ℝ) ≤ X^(0.004:ℝ) ∧
      ∑ k ∈ t, wt2 χ f x L k ≤ ∑ k ∈ u, wt2 χ f x L k + 2*errC B*x^2/R^65 := by
  induction m using Nat.strong_induction_on generalizing R t with
  | ind m ih =>
    have h0 : 0 < R := by linarith only [hl,hlr]
    have h1 : 1 ≤ R := by linarith only [hl,hlr]
    by_cases hstop : log X ≤ R^10000000
    · have hc := errC_pos hB
      exact ⟨t,Subset.rfl,noisy_card hq χ hf hr hX hrx hstop hn hnX ht ht',
        le_add_of_nonneg_right (by positivity)⟩
    have hstep : (R^100)^100000 ≤ log X := by
      rw [← pow_mul,show (100:ℕ)*100000 = 10000000 by norm_num]
      exact le_of_not_ge hstop
    have hbig := (next_grows hr).trans (pow_le_pow_right₀ h1 (by norm_num : 100 ≤ 10000000))
    have hpos : 0 < m := by
      by_contra! h
      have he : m = 0 := by omega
      rw [he,Nat.cast_zero,add_zero] at hm
      exact hstop ((hm.trans (by linarith only : R ≤ R+1)).trans hbig)
    have hm' : log X ≤ R^100 + ((m-1:ℕ):ℝ) := by
      rw [Nat.cast_sub hpos,Nat.cast_one]
      linarith only [hm,next_grows hr]
    have hls : L ≤ R^100 := hlr.trans (le_self_pow₀ h1 (by norm_num))
    let p := noisy χ f (R^100)
    let v := t.filter p
    let w := t.filter (fun k => ¬ p k)
    have hv : v ⊆ t := filter_subset _ _
    have hw : w ⊆ t := filter_subset _ _
    obtain ⟨u,hu,hcard,he⟩ := ih (m-1) (by omega) (next_high hr) hls hstep hm'
      (hv.trans ht) (fun _ hk => (mem_filter.mp hk).2)
    have hd := discard hq χ hf hB hX hr hstep hl hlr hx hbx (hs _ hls hstep)
      hn hn' (hw.trans ht) (fun k hk => ht' k (hw hk)) (fun _ hk => (mem_filter.mp hk).2)
    refine ⟨u,hu.trans hv,hcard,?_⟩
    rw [← sum_filter_add_sum_filter_not t p]
    exact (add_le_add he hd).trans ((add_assoc _ _ _).le.trans
      (add_le_add_right (step_cost hr hB x) _))

theorem thinning :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {X L H x B : ℝ} {q : G} (χ : GaussianChar q)
      {f : G → ℂ} {n j : ℕ}, Scales X L H → L₀ ≤ L → 1 ≤ B → X/L^26 < x → x ≤ B^2*X →
      q ≠ 0 → Mult f → 0 < n → 4*(n:ℝ) ≤ radial X L H →
      ∃ u ⊆ exceptions χ f L n j, (u.card:ℝ) ≤ X^(0.004:ℝ) ∧
        ∑ k ∈ exceptions χ f L n j, wt2 χ f x L k ≤
          ∑ k ∈ u, wt2 χ f x L k + 2*errC B*x^2/L^65 := by
  obtain ⟨L₁,h1,hs⟩ := B2.prep
  refine ⟨max L₁ (exp 1000000),h1.trans (le_max_left _ _),?_⟩
  intro X L H x B q χ f n j hscale hL hB hx hbx hq hf hn hn'
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  have h2 := h1.trans hl
  have h0 : 0 < L := by linarith
  have hs' (S : ℝ) (hS : L ≤ S) (hS' : S^100000 ≤ log X) : sieveAt X B S :=
    (hs (artificial_scales hscale.1 (hl'.trans hS) hS') (hl.trans hS)
      (by linarith : 1 ≤ 2*B)).2
  have hcut : 1 ≤ (cut L 0.96 : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (exp_pos (L^(0.96:ℝ))))
  have hn1 := cofactor_size hscale hl' hx hn' zero_lt_one hcut
  rw [div_one] at hn1
  have hX : 0 < X := by linarith [hscale.1]
  have hX' : X/L^26 < X :=
    div_lt_self hX (one_lt_pow₀ (by linarith) (by norm_num))
  have hn2 := cofactor_size hscale hl' hX' hn' zero_lt_one hcut
  rw [div_one] at hn2
  have hlim := (scale_limit hscale.1 h0).mp hscale.2.1
  apply descend hq χ hf hB hscale.1 h2 hx hbx hs' hn hn1 hn2 ⌈log X⌉₊ hl' le_rfl hlim
  · exact (Nat.le_ceil _).trans (le_add_of_nonneg_left h0.le)
  · exact filter_subset _ _
  · exact fun _ hk => noisy_of_loud hl' (mem_filter.mp hk).2.1

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def Sparse : Prop :=
  ∀ B D : ℝ, 1 ≤ B → 0 < D →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → j < 4 → (∀ u, IsUnit u → f u = g u ^ j) →
    L₀ ≤ L → X/L^26 < x → x ≤ B^2*X → 1 ≤ N q → N q ≤ L^4 →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    ∀ t ⊆ rect n, (t.card:ℝ) ≤ X^(0.004:ℝ) →
    (∀ k ∈ t, admiss q χ j k) → (∀ k ∈ t, distant χ f X L D k) →
    ∑ k ∈ t, wt2 χ f x L k ≤ (C*x/L^13)^2

theorem exceptional_of_sparse (h : Sparse) : Exceptional := by
  intro B D hB hD
  obtain ⟨C,T,hC,hT,he⟩ := h B D hB hD
  obtain ⟨U,hU,hu⟩ := thinning
  have hc := errC_pos hB
  refine ⟨C+2*errC B+1,max T U,by positivity,hU.trans (le_max_right _ _),?_⟩
  intro X L H x f j q χ n hs hf hj hju hL hx hbx hq hq' hn hn' hd
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hl : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hqn : q ≠ 0 := nzN (by linarith)
  obtain ⟨t,ht,hcard,ht'⟩ := hu (j:=j) χ hs h2 hB hx hbx hqn hf hn hn'
  have hh := he X L H x f j q χ n hs hf hj hju h1 hx hbx hq hq' hn hn' t
    (ht.trans (filter_subset _ _)) hcard (fun _ hk => (mem_filter.mp (ht hk)).2.2)
    (fun _ hk => hd _ (ht hk))
  refine ht'.trans ((add_le_add hh (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hl (by norm_num : 26 ≤ 65)))).trans ?_)
  have h3 : C^2 + 2*errC B ≤ (C + 2*errC B + 1)^2 := by nlinarith only [hc,hC,mul_pos hc hC,sq_nonneg (errC B)]
  calc
    _ = (C^2 + 2*errC B)*(x/L^13)^2 := by ring
    _ ≤ (C + 2*errC B + 1)^2*(x/L^13)^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = _ := by ring

end B2.Polar
end

theorem boxes_of_sparse (h : B2.Polar.Sparse) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_exceptional (B2.Polar.exceptional_of_sparse h)
