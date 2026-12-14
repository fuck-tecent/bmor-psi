import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Quadrature
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRingSum
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjMixed

/- WeightProfile -/
section SourceWeightProfile

namespace WangSieve
open Finset Block

lemma profile_linear (I : Finset ℕ) (c : ℕ → ℝ) {M B : ℝ} (hM : 0 ≤ M)
    (hc : ∑ d ∈ I, |c d| ≤ B) (f : ℕ → ℝ → ℝ)
    (hf : ∀ d ∈ I, LittleProfile M (f d)) :
    LittleProfile (B*M) (fun x => ∑ d ∈ I, c d * f d x) := by
  classical
  unfold LittleProfile at hf
  choose! f₁ f₂ f₃ f₄ hh using hf
  let g (F : ℕ → ℝ → ℝ) (x : ℝ) := ∑ d ∈ I, c d * F d x
  refine ⟨g f₁,g f₂,g f₃,g f₄,?_⟩
  intro x hx hx'
  have hder (F G : ℕ → ℝ → ℝ) (h : ∀ d ∈ I, HasDerivAt (F d) (G d x) x) :
      HasDerivAt (g F) (g G x) x :=
    HasDerivAt.fun_sum (A:=fun d y => c d * F d y) (fun d hd => (h d hd).const_mul (c d))
  have hb (F : ℕ → ℝ → ℝ) (h : ∀ d ∈ I, |F d x| ≤ M) : |g F x| ≤ B*M := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hM))
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h d hd) (abs_nonneg _)
  exact ⟨hder f f₁ (fun d hd => (hh d hd x hx hx').1),
    hder f₁ f₂ (fun d hd => (hh d hd x hx hx').2.1),
    hder f₂ f₃ (fun d hd => (hh d hd x hx hx').2.2.1),
    hder f₃ f₄ (fun d hd => (hh d hd x hx hx').2.2.2.1),
    hb f (fun d hd => (hh d hd x hx hx').2.2.2.2.1),
    hb f₁ (fun d hd => (hh d hd x hx hx').2.2.2.2.2.1),
    hb f₂ (fun d hd => (hh d hd x hx hx').2.2.2.2.2.2.1),
    hb f₃ (fun d hd => (hh d hd x hx hx').2.2.2.2.2.2.2.1),
    hb f₄ (fun d hd => (hh d hd x hx hx').2.2.2.2.2.2.2.2)⟩

theorem weighted_profile : WeightedProfile := by
  obtain ⟨C,hC,h⟩ := smooth_block_estimate
  intro δ hδ
  refine ⟨(1+δ⁻¹)*C,one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hC,?_⟩
  intro R U P t hr hu hu' hp hp' ht ht'
  rw [show (1+δ⁻¹)*C*(P:ℝ)^δ*(R^2/U) = (1+δ⁻¹)*(P:ℝ)^δ*(C*(R^2/U)) by ring]
  simp_rw [weighted_eq R _ P ht]
  refine profile_linear _ _ (by positivity) (coeff_sum ht ht' hδ)
    (fun d x => blockDiff R P (t*d) (U*x)) ?_
  intro d hd
  obtain ⟨hd1,hd'⟩ := mem_Icc.mp hd
  exact h R U P (t*d) hr hu hu' hp hp' (Nat.mul_pos ht hd1) (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht).mp hd')

end WangSieve

end SourceWeightProfile

/- ProjMass -/
section SourceProjMass

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

namespace Switch

lemma mass_nonneg (R : ℝ) (P Y : ℕ) {A : Finset ZPoint}
    (ha : ∀ v ∈ A, prim v) (a : Label) : 0 ≤ massSum R P Y A a := by
  exact sum_nonneg fun q _ => mul_nonneg
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (psi_nonneg q)) (f_nonneg R q))
    (sum_nonneg fun t _ => kform_nonneg ha a t)

lemma diag_nonneg (R : ℝ) (P : ℕ) : 0 ≤ diag R P :=
  sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (f_nonneg R q)

lemma mass_partition {ι : Type*} [DecidableEq ι] {c : ZPoint → ι} {J : Finset ι} {A : Finset ZPoint}
    (R : ℝ) (P Y : ℕ) (a : Label) (h : ∀ v ∈ A, c v ∈ J) (ha : ∀ v ∈ A, prim v) :
    massSum R P Y A a ≤ J.card * ∑ i ∈ J, massSum R P Y (A.filter (fun v => c v = i)) a := by
  unfold massSum
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have hn : 0 ≤ hWeight q * F R q :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (psi_nonneg q)) (f_nonneg R q)
  rw [← mul_sum,mul_left_comm (J.card:ℝ),sum_comm]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have : NeZero t := ⟨(Nat.pos_of_mem_divisors (mem_filter.mp ht).1).ne'⟩
  exact kform_partitions a h ha t

end Switch

open Switch

variable {A : Finset ZPoint} {α R N G : ℝ} {P : ℕ}

lemma ScaleData.rsize (h : ScaleData α R N P G) : R^2 ≤ switchSize α R N := by
  have hr := h.rpos
  have hn := h.npos
  exact le_add_of_nonneg_right (by positivity)

lemma ScaleData.mass_frame (h : ScaleData α R N P G)
    (hd : diag R P ≤ R^2 * G) (ha : Shape N A) {X S : ZPoint → ℝ}
    (hf : Frame A X S) (a : Label) :
    massSum R P ⌊N/R⌋₊ A a ≤ (1+2*shellFactor)*G^4*switchSize α R N*wt A a := by
  rw [mass_identity h.radius h.period_n ha a]
  have hh := (le_abs_self _).trans (h.framed ha hf a)
  have hw := wt_nonneg A a
  have hg := h.gpos
  have h1 : diag R P ≤ G^4 * switchSize α R N :=
    hd.trans ((le_of_eq (mul_comm _ _)).trans (mul_le_mul
      (le_self_pow₀ h.cost (by norm_num : (4:ℕ) ≠ 0)) h.rsize (sq_nonneg _) (by positivity)))
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right h1 hw) hh) (le_of_eq (by ring))

def mainFactor : ℝ := 2*(1+2*shellFactor) + 1

lemma mainFactor_one : 1 ≤ mainFactor := by unfold mainFactor; linarith [shellFactor_pos]

lemma ScaleData.whole (h : ScaleData α R N P G)
    (hd : diag R P ≤ R^2 * G) (ha : Shape N A) (a : Label) :
    |mixed (Icc 1 ⌊N/R⌋₊) A A a a (byDist (weightedDiff R P))| ≤
      mainFactor * G^5 * switchSize α R N * wt A a := by
  rcases A.eq_empty_or_nonempty with he | he
  · simp [he,mixed,wt]
  obtain ⟨u,hu⟩ := he
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near h.area (by norm_num : (1:ℝ)<2)
  have hj := ha.radix_range hu hk'
  let J := range (k+2)
  let B := (1+2*shellFactor)*G^4*switchSize α R N
  have hg := h.gpos
  have hw := wt_nonneg A a
  have hsize := h.size_nonneg
  have hb : 0 ≤ B := by
    have := shellFactor_pos
    unfold B
    positivity
  have hjc : (J.card:ℝ) ≤ 2*G := by
    have hc := h.depth k (hk.trans (le_trans (by linarith [h.area] : N ≤ 8*N) h.n_upper))
    unfold J
    rw [card_range,Nat.cast_add,Nat.cast_ofNat]
    linarith [h.cost]
  have hm : massSum R P ⌊N/R⌋₊ A a ≤ 2*G*(B*wt A a) := by
    refine le_trans (mass_partition R P _ a hj ha.primitive) (mul_le_mul hjc ?_
      (sum_nonneg fun _ _ => mass_nonneg _ _ _ (fun v hv => ha.primitive v (mem_filter.mp hv).1) _)
      (by positivity))
    rw [← wt_partitions a hj,mul_sum]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨X,S,hf⟩ := ha.radix_frame hu i
    exact h.mass_frame hd (ha.subset (filter_subset _ _)) hf a
  have ht : diag R P * wt A a ≤ G^5 * switchSize α R N * wt A a := by
    refine mul_le_mul_of_nonneg_right (hd.trans ?_) hw
    rw [mul_comm]
    exact mul_le_mul (le_self_pow₀ h.cost (by norm_num : (5:ℕ) ≠ 0)) h.rsize
      (sq_nonneg _) (by positivity)
  rw [eq_sub_iff_add_eq'.mpr (mass_identity h.radius h.period_n ha a).symm]
  have hnn := mass_nonneg R P ⌊N/R⌋₊ ha.primitive a
  have hdn := mul_nonneg (diag_nonneg R P) hw
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg hnn,abs_of_nonneg hdn]
  exact le_trans (add_le_add hm ht) (le_of_eq (by unfold mainFactor B; ring))

end

end WangSieve

end SourceProjMass

/- ProjOpen -/
section SourceProjOpen

namespace WangSieve

open Finset RPoint Switch
open scoped Classical

noncomputable section

lemma LittleProfile.mono {f : ℝ → ℝ} {a b : ℝ} (h : LittleProfile a f) (hab : a ≤ b) :
    LittleProfile b f := by
  obtain ⟨f1,f2,f3,f4,ht⟩ := h
  refine ⟨f1,f2,f3,f4,?_⟩
  intro x hx hy
  obtain ⟨d1,d2,d3,d4,h0,h1,h2,h3,h4⟩ := ht x hx hy
  exact ⟨d1,d2,d3,d4,h0.trans hab,h1.trans hab,h2.trans hab,h3.trans hab,h4.trans hab⟩

lemma setup_scale {α δ : ℝ} (ha : 1 ≤ α) (hb : α ≤ 2) (hd : 0 < δ) (h : SecondExp α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R N : ℝ) (P : ℕ),
      1 ≤ R → 1 ≤ N → N ≤ R^2 → 16*R^2 ≤ P → (P:ℝ) ≤ 32*R^2 →
      let G := C * (32*(R*N)^2)^δ
      ScaleData α R N P G ∧ diag R P ≤ R^2*G := by
  obtain ⟨a,ha0,h1⟩ := h δ hd
  obtain ⟨b,hb0,h2⟩ := weighted_profile δ hd
  obtain ⟨c,hc0,h3⟩ := weighted_flat
  let C := a+b+c+geomCost δ+(1+δ⁻¹)
  have hg0 := geomCost_one hd
  have hd' := inv_pos.mpr hd
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro R N P hr hn hN hp hp'
  let X := 32*(R*N)^2
  let G := C * X^δ
  have hr0 := zero_lt_one.trans_le hr
  have hn0 := zero_lt_one.trans_le hn
  have hRN := one_le_mul_of_one_le_of_one_le hr hn
  have hX : 1 ≤ X := by unfold X; nlinarith
  have hPX : (P:ℝ) ≤ X := hp'.trans (by
    unfold X
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le
      (le_mul_of_one_le_right hr0.le hn) _) (by norm_num))
  have hP : 1 ≤ P := by
    have hh : (1:ℝ) ≤ P := by nlinarith
    exact_mod_cast hh
  have hCG : C ≤ G := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hX hd.le)
  have hscale (d x : ℝ) (h0 : 0 ≤ d) (h' : d ≤ C) (hx : 0 ≤ x) (hx' : x ≤ X) :
      d * x^δ ≤ G := mul_le_mul h' (Real.rpow_le_rpow hx hx' hd.le)
        (by positivity) (by linarith)
  have hsmall (d : ℝ) (h0 : 0 ≤ d) (h' : d ≤ C) : d * (P:ℝ)^δ ≤ G :=
    hscale d P h0 h' (Nat.cast_nonneg _) hPX
  refine ⟨⟨ha,hb,hr,hn,hN,hp,hC.trans hCG,?_,?_,?_,?_⟩,?_⟩
  · intro k hk
    exact (dyad_cost hd hk).trans (hscale _ _ (geomCost_pos hd).le
      (by unfold C; linarith) (by linarith) le_rfl)
  · intro T U hT hT' hU hU'
    have hT1 : T ≤ N := hT'.trans (div_le_self hn0.le hr)
    have hU1 : 1 ≤ 8*U := by nlinarith [one_le_mul_of_one_le_of_one_le hr hT]
    have hQ1 : 1 ≤ 2*T := by linarith
    have htu : 2*T*(8*U) ≤ X := by
      have he : T*U ≤ (R*N)^2 := by
        rw [sq]
        exact mul_le_mul (hT1.trans (le_mul_of_one_le_left hn0.le hr))
          (hU'.trans (le_mul_of_one_le_left hn0.le hr)) (by linarith) (by positivity)
      unfold X
      nlinarith
    intro A hA I hI z
    refine le_trans (h1 _ _ hQ1 hU1 A hA I hI z) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine mul_le_mul_of_nonneg_right (hscale a _ ha0.le (by unfold C; linarith)
      (mul_nonneg (by linarith) (by linarith)) htu) ?_
    exact add_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  · intro t ht ht'
    obtain ⟨hh,hh'⟩ := h3 R P t hr ht ht'
    exact ⟨hh.trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold C; linarith : c ≤ C) hCG) (by positivity)),hh'⟩
  · intro U t hU hU' ht ht'
    have h16 : 16*U ≤ R*P := le_trans (by linarith : 16*U ≤ (P:ℝ))
      (le_mul_of_one_le_left (by positivity) hr)
    exact (h2 R U P t hr hU (by nlinarith) (by nlinarith) h16 ht ht').mono
      (mul_le_mul_of_nonneg_right (hsmall b (by linarith) (by unfold C; linarith)) (by positivity))
  · exact (diag_bound hr hP hd).trans (mul_le_mul_of_nonneg_left
      (hsmall (1+δ⁻¹) (by positivity) (by unfold C; linarith)) (sq_nonneg _))

end

end WangSieve

end SourceProjOpen

/- ProjRecurBounds -/
section SourceProjRecurBounds

namespace WangSieve.ExpLift

noncomputable section

lemma contracts {t : ℝ} (ht : 1 ≤ t) : 1 ≤ 2-1/t ∧ 2-1/t ≤ 2 := by
  have ht0 := zero_lt_one.trans_le ht
  have h1 : 1/t ≤ 1 := (div_le_one ht0).mpr ht
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

lemma q_parameters {Q N α : ℝ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hα : 1 ≤ α) :
    ∃ Y : ℝ, Q ≤ Y ∧ 4*N ≤ Y^2 ∧ Y*N ≤ 2*(Q*N)^5 ∧
      Y^2 + N^(2*α-1) * Y^(2-2*α) ≤ 5*(Q^2 + N^(2-1/α)) := by
  let s := 2-1/α
  let T := N^(s/2)
  let Y := max Q (2*T)
  have ha0 := zero_lt_one.trans_le hα
  have hq0 := zero_lt_one.trans_le hQ
  have hn0 := zero_lt_one.trans_le hN
  have hqn := one_le_mul_of_one_le_of_one_le hQ hN
  have hpn : N ≤ Q*N := le_mul_of_one_le_left hn0.le hQ
  have hpq : Q ≤ Q*N := le_mul_of_one_le_right hq0.le hN
  have hs : 1 ≤ s ∧ s ≤ 2 := contracts hα
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn0 _
  have ht : T ≤ N := by
    exact (Real.rpow_le_rpow_of_exponent_le hN
      (show s/2 ≤ 1 by linarith [hs.2])).trans_eq (Real.rpow_one _)
  have ht2 : T^2 = N^s := by
    unfold T
    rw [← Real.rpow_mul_natCast hn0.le]
    congr 1
    push_cast
    ring
  have htY : 2*T ≤ Y := le_max_right _ _
  have hqY : Q ≤ Y := le_max_left _ _
  refine ⟨Y,hqY,?_,?_,?_⟩
  · have hN' : N ≤ N^s :=
      (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hN hs.1)
    calc
      _ ≤ 4 * N^s := by gcongr
      _ = (2*T)^2 := by rw [← ht2]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) htY _
  · have hY : Y ≤ 2*(Q*N) := max_le (by linarith only [hpq,hq0]) (by linarith only [ht,hpn])
    calc
      _ ≤ 2*(Q*N)*(Q*N) := mul_le_mul hY hpn hn0.le (by positivity)
      _ = 2*(Q*N)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hqn (by decide)) (by norm_num)
  · have hY2 : Y^2 ≤ Q^2 + 4*N^s := by
      rcases le_total Q (2*T) with h|h
      · rw [show Y = 2*T from max_eq_right h,← ht2]
        nlinarith only [sq_nonneg Q]
      · rw [show Y = Q from max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    have hstep : N^(2*α-1) * Y^(2-2*α) ≤ N^s := by
      have hexp : 2*α-1+s/2*(2-2*α) = s := by
        unfold s
        field_simp
        ring
      calc
        _ ≤ N^(2*α-1) * T^(2-2*α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hT0
            (by linarith only [hT0,htY]) (by linarith only [hα])) (by positivity)
        _ = N^s := by
          unfold T
          rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,hexp]
    change _ ≤ 5*(Q^2+N^s)
    linarith only [hY2,hstep,sq_nonneg Q]

lemma n_parameters {Q N β : ℝ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hβ : 1 ≤ β) :
    ∃ Y : ℝ, N ≤ Y ∧ Q^2 ≤ Y ∧ Q*Y ≤ 2*(Q*N)^5 ∧
      Y + Q^2 * (max 1 (Q^4/Y))^(β-1) ≤ 2*(Q^(2*(2-1/β)) + N) := by
  let s := 2-1/β
  let T := Q^(2*s)
  let Y := max N T
  have hb0 := zero_lt_one.trans_le hβ
  have hq0 := zero_lt_one.trans_le hQ
  have hn0 := zero_lt_one.trans_le hN
  have hqn := one_le_mul_of_one_le_of_one_le hQ hN
  have hpn : N ≤ Q*N := le_mul_of_one_le_left hn0.le hQ
  have hpq : Q ≤ Q*N := le_mul_of_one_le_right hq0.le hN
  have hs : 1 ≤ s ∧ s ≤ 2 := contracts hβ
  have hT0 : 0 < T := Real.rpow_pos_of_pos hq0 _
  have htY : T ≤ Y := le_max_right _ _
  have hnY : N ≤ Y := le_max_left _ _
  refine ⟨Y,hnY,?_,?_,?_⟩
  · rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le hQ
      (show 2 ≤ 2*s by linarith [hs.1])).trans htY
  · have ht : T ≤ Q^4 := by
      rw [← Real.rpow_ofNat Q 4]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith [hs.2])
    have hY : Y ≤ (Q*N)^4 :=
      max_le (hpn.trans (le_self_pow₀ hqn (by decide)))
        (ht.trans (pow_le_pow_left₀ hq0.le hpq _))
    calc
      _ ≤ Q*N*(Q*N)^4 := mul_le_mul hpq hY (hn0.le.trans hnY) (by positivity)
      _ = (Q*N)^5 := by ring
      _ ≤ _ := by linarith only [show (0:ℝ) ≤ (Q*N)^5 by positivity]
  · have hm : max 1 (Q^4/Y) ≤ Q^(2/β) := by
      refine max_le (Real.one_le_rpow hQ (by positivity)) ?_
      calc
        _ ≤ Q^4/T := div_le_div_of_nonneg_left (by positivity) hT0 htY
        _ = Q^(2/β) := by
          unfold T
          rw [← Real.rpow_ofNat Q 4, ← Real.rpow_sub hq0]
          congr 1
          unfold s
          ring
    have hstep : Q^2 * (max 1 (Q^4/Y))^(β-1) ≤ T := by
      calc
        _ ≤ Q^2 * (Q^(2/β))^(β-1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hm
            (sub_nonneg.mpr hβ)) (sq_nonneg _)
        _ = T := by
          unfold T
          rw [← Real.rpow_mul hq0.le, ← Real.rpow_two, ← Real.rpow_add hq0]
          congr 1
          unfold s
          field_simp
          ring
    have hY : Y ≤ N+T := max_le (le_add_of_nonneg_right hT0.le)
      (le_add_of_nonneg_left hn0.le)
    change _ ≤ 2*(T+N)
    linarith only [hstep,hY,hn0]

lemma exponent_loss {s t ε : ℝ} (hs : 0 ≤ s) (ht : 1 ≤ t) (he : 0 < ε)
    (h : s ≤ 2*t^5) : s^(ε/5) ≤ 2^(ε/5)*t^ε := by
  have ht0 := zero_lt_one.trans_le ht
  apply (Real.rpow_le_rpow hs h (by positivity : 0 ≤ ε/5)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul ht0.le]
  push_cast
  rw [show 5*(ε/5) = ε by ring]

end
end WangSieve.ExpLift

end SourceProjRecurBounds

/- ProjRecur -/
section SourceProjRecur

namespace WangSieve

open Finset

noncomputable section

namespace ExpLift

lemma lower {Q N B Y M D : ℝ} (h : Delta Y M D) (hq : Q ≤ Y) (hn : N ≤ M)
    (hb : D ≤ B) : Delta Q N B := by
  intro A hA I hI b
  have hI' (q : ℕ) (hq' : q ∈ I) : 0 < q ∧ (q:ℝ) ≤ Y ∧ 1 ∣ q :=
    ⟨(hI q hq').1,(hI q hq').2.1.trans hq,(hI q hq').2.2⟩
  exact (h A (hA.mono hn) I hI' b).trans (mul_le_mul_of_nonneg_right hb (by positivity))

lemma first_step {α : ℝ} (hα : 1 ≤ α) (h : WideQ α) : FirstExp (2-1/α) := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := h (ε/5) (by positivity)
  refine ⟨5*C*2^(ε/5),by positivity,?_⟩
  intro Q N hQ hN
  have hn0 := zero_lt_one.trans_le hN
  obtain ⟨Y,hY,hY',h₁,h₂⟩ := q_parameters hQ hN hα
  have hy0 := zero_lt_one.trans_le (hQ.trans hY)
  apply lower (hf Y N (hQ.trans hY) hN hY') hY le_rfl
  have he := exponent_loss (by positivity) (one_le_mul_of_one_le_of_one_le hQ hN) hε h₁
  calc
    _ ≤ C * (2^(ε/5)*(Q*N)^ε) * (5*(Q^2 + N^(2-1/α))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hC.le) h₂ (by positivity) (by positivity)
    _ = _ := by ring

lemma second_step {β : ℝ} (hβ : 1 ≤ β) (h : WideN β) : SecondExp (2-1/β) := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := h (ε/5) (by positivity)
  refine ⟨2*C*2^(ε/5),by positivity,?_⟩
  intro Q N hQ hN
  have hq0 := zero_lt_one.trans_le hQ
  have hn0 := zero_lt_one.trans_le hN
  obtain ⟨Y,hY,hY',h₁,h₂⟩ := n_parameters hQ hN hβ
  have hy0 := hn0.trans_le hY
  apply lower (hf Q Y hQ (hN.trans hY) hY') le_rfl hY
  have he := exponent_loss (by positivity) (one_le_mul_of_one_le_of_one_le hQ hN) hε h₁
  calc
    _ ≤ C * (2^(ε/5)*(Q*N)^ε) * (2*(Q^(2*(2-1/β)) + N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hC.le) h₂ (by positivity) (by positivity)
    _ = _ := by ring

def level (n : ℕ) : ℝ := 1 + 1 / ((n:ℝ) + 1)

lemma level_bounds (n : ℕ) : 1 ≤ level n ∧ level n ≤ 2 := by
  have h : 1 / ((n:ℝ)+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold level
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma level_succ (n : ℕ) : level (n+1) = 2 - 1/level n := by
  unfold level
  push_cast
  field_simp
  ring

lemma iterate (hi : FirstExp 2)
    (hP : ∀ α : ℝ, 1 ≤ α → α ≤ 2 → SecondExp α → WideQ α)
    (hD : ∀ β : ℝ, 1 ≤ β → β ≤ 2 → FirstExp β → WideN β) :
    ∀ n : ℕ, FirstExp (level (2*n)) := by
  intro n
  induction n with
  | zero => norm_num [level]; exact hi
  | succ n ih =>
      have hb := level_bounds (2*n)
      have ha := level_bounds (2*n+1)
      have hh : SecondExp (level (2*n+1)) := by
        rw [level_succ]
        exact second_step hb.1 (hD _ hb.1 hb.2 ih)
      rw [show 2*(n+1) = 2*n+1+1 by omega,level_succ]
      exact first_step ha.1 (hP _ ha.1 ha.2 hh)

lemma choose_step {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, level (2*n) ≤ 1+ε/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' := (div_lt_iff₀ hε).mp hn
  refine ⟨n,add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

lemma finish {Q N β ε : ℝ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    (hε : 0 < ε) (hβ : β ≤ 1+ε/2) :
    (Q*N)^(ε/2) * (Q^2 + N^β) ≤ (Q*N)^ε * (Q^2 + N^(1:ℝ)) := by
  have hq0 := zero_lt_one.trans_le hQ
  have hn0 := zero_lt_one.trans_le hN
  have hqn := one_le_mul_of_one_le_of_one_le hQ hN
  have h1 := Real.one_le_rpow hqn (by positivity : 0 ≤ ε/2)
  have h2 : N^β ≤ (Q*N)^(ε/2) * N := by
    calc
      _ ≤ N^(1+ε/2) := Real.rpow_le_rpow_of_exponent_le hN hβ
      _ = N^(ε/2)*N := by rw [Real.rpow_add hn0,Real.rpow_one,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn0.le
        (le_mul_of_one_le_left hn0.le hQ) (by positivity)) hn0.le
  rw [Real.rpow_one]
  calc
    _ ≤ (Q*N)^(ε/2) * ((Q*N)^(ε/2)*Q^2 + (Q*N)^(ε/2)*N) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (sq_nonneg _) h1) h2)
        (by positivity)
    _ = _ := by
      rw [← mul_add,← mul_assoc,← Real.rpow_add (by positivity),add_halves]

end ExpLift

/-- The alternating improvements 2 → 3/2 → 4/3 → ⋯ suffice to prove the
endpoint with an arbitrary positive ε loss. The iteration length depends on
ε only, so every implicit constant is independent of Q and N. -/
theorem sieve_of_steps (hi : FirstExp 2)
    (hP : ∀ α : ℝ, 1 ≤ α → α ≤ 2 → SecondExp α → WideQ α)
    (hD : ∀ β : ℝ, 1 ≤ β → β ≤ 2 → FirstExp β → WideN β) : FirstExp 1 := by
  intro ε hε
  obtain ⟨n,hn⟩ := ExpLift.choose_step hε
  obtain ⟨C,hC,hf⟩ := ExpLift.iterate hi hP hD n (ε/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro Q N hQ hN
  apply ExpLift.lower (hf Q N hQ hN) le_rfl le_rfl
  rw [mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (ExpLift.finish hQ hN hε hn) hC.le

end
end WangSieve

end SourceProjRecur

/- ProjRoot -/
section SourceProjRoot

namespace WangSieve

theorem rationalSieve_of_recursions
    (hP : ∀ α : ℝ, 1 ≤ α → α ≤ 2 → SecondExp α → MainWindow α)
    (hD : ∀ β : ℝ, 1 ≤ β → β ≤ 2 → FirstExp β → WideN β) :
    RationalSieve :=
  (sieve_of_steps initial_estimate (fun α ha hb h => (hP α ha hb h).wide) hD).rational

end WangSieve

end SourceProjRoot

/- ProjWide -/
section SourceProjWide

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

theorem switched_estimate {α : ℝ} (ha : 1 ≤ α) (hb : α ≤ 2) (h : SecondExp α) :
    SwitchedEstimate α := by
  intro ε hε
  let δ := ε / 10
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,H⟩ := setup_scale ha hb hd h
  let B := mainFactor * (C * (32:ℝ)^δ)^5
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le mainFactor_one
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (by norm_num) hd.le)))
  refine ⟨B,hB,?_⟩
  intro R N P hr hn hN hp hp' A hA a
  obtain ⟨hs,he⟩ := H R N P hr hn hN hp hp'
  have h0 : 0 < R*N := mul_pos (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hn)
  have hx : mainFactor * (C * (32*(R*N)^2)^δ)^5 = B*(R*N)^ε := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_natCast_mul h0.le,
      ← mul_assoc C,mul_pow,← Real.rpow_mul_natCast h0.le]
    have hδ : ((2:ℕ):ℝ)*δ*((5:ℕ):ℝ) = ε := by unfold δ; push_cast; ring
    rw [hδ,← mul_assoc]
  have hh := hs.whole he hA a
  rwa [hx] at hh

theorem primal_step (α : ℝ) (ha : 1 ≤ α) (hb : α ≤ 2) (h : SecondExp α) : MainWindow α :=
  main_of_switched ha hb (switched_estimate ha hb h)

theorem rational_of_wideN
    (hD : ∀ β : ℝ, 1 ≤ β → β ≤ 2 → FirstExp β → WideN β) :
    RationalSieve :=
  rationalSieve_of_recursions primal_step hD

end

end WangSieve

end SourceProjWide
