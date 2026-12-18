import Conjectures.Erdos.P124.Part34
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFClockLaw
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K r : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε η : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ} {B : Finset ℕ} {p : ℕ → ℕ → ℝ}

noncomputable def epfRawGauge (S : Finset ℝ) :=
  epfGaugeOf S (fun _ _ => 1)

lemma epf_raw (S : Finset ℝ) (v : ℕ) :
    epfRawGauge S v = Real.log (epfPack S v) := by
  obtain ⟨Q,hq,hq',he⟩ := epf_best_max S (fun _ => 1) v
  obtain ⟨R,hr,hr',he'⟩ := epf_pack_max S v
  unfold epfRawGauge epfGaugeOf
  congr 1
  apply le_antisymm
  · rw [← he,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (epf_pack_le hq hq')
  · have hh := epf_best_le hr hr' (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,mul_one,he'] at hh
    exact hh

lemma epf_raw_gauge (h : epfSpan u S) (hs : S.Nonempty) (v : ℕ) :
    epfGauge u v S (epfRawGauge S) :=
  epf_gauge_of h hs (fun _ _ _ => one_pos) (fun _ _ _ _ _ _ _ => le_rfl)

lemma epf_raw_cost (h : epfSpan u S) (hs : S.Nonempty) (v : ℕ) :
    Real.log (1+(epfPack S v:ℝ)) ≤ epfRawGauge S v-epfRawGauge S u+12 := by
  have hh : epfRawGauge S u ≤ 11 := epf_gauge_unit (w:=fun _ _ => 1) h hs
    (fun _ _ => one_pos) (fun _ _ => le_rfl)
  have hp := epf_pack_pos hs v
  have h₀ : (1:ℝ) ≤ epfPack S v := by exact_mod_cast hp
  have he := Real.log_le_log (by positivity) (show (1:ℝ)+epfPack S v ≤ 2*epfPack S v by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  rw [epf_raw S v]
  linarith [Real.log_two_lt_d9]

def epfClockLaw (B : Finset ℕ) (r : ℕ) (γ D : ℝ) : Prop :=
  ∀ (c : Fin r → ℕ) (J : ℕ) (ε : ℝ), 0 < ε →
  ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type} {I : Finset ι} {lo hi : ι → ℕ} {U V : Finset ℕ}
      {u N : ℕ} {S : ι → Finset ℝ},
      epfWindows I lo hi u N →
      (∀ i ∈ I, epfOrdinary U V (lo i) (hi i) J γ) →
      (∀ i ∈ I, epfSpan (lo i) (S i)) →
      (∀ i ∈ I, ∀ x ∈ S i, epfOrigin B c U (lo i) N x) →
      ∑ i ∈ I, Real.log (1+(epfPack (S i) (hi i):ℝ)) ≤ ε*U.card + D*V.card +
        L*(epfLL (N-u)+I.card)

lemma epf_clock_law (hb : epfModel B p) (r : ℕ) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ epfClockLaw B r γ D := by
  obtain ⟨a,ha,b,hb',H⟩ := hb.axes
  let C := epfMixer a r
  refine ⟨epfGamma C 2/4,epfTax C 2,div_pos (epf_gamma_pos _ _) (by norm_num),
    epf_tax_pos _ _,?_⟩
  intro c J ε he
  let E := a*∑ i, c i
  obtain ⟨L,hL,hg⟩ := epf_levy_all a b 2 E J C H he
  refine ⟨L+12,by linarith,?_⟩
  intro ι I lo hi U V u N S hw ho hs hx
  let Q := I.filter fun i => (S i).Nonempty
  have hq : Q ⊆ I := filter_subset _ _
  have hn (i) (hi' : i ∈ Q) := (mem_filter.mp hi').2
  have hw' : epfWindows Q lo hi u N :=
    ⟨fun i h => hw.range i (hq h),fun i h j h' => hw.apart i (hq h) j (hq h')⟩
  have h₀ := hg hw' (fun i h => epf_mix_route H ha hb' (hx i (hq h)))
    (fun i h => epf_raw_gauge (hs i (hq h)) (hn i h) _) (fun i h => ho i (hq h))
  have hh := sum_le_sum (s:=Q) fun i h => epf_raw_cost (hs i (hq h)) (hn i h) (hi i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  rw [← sum_subset hq (by
    intro i hi' hn
    have hh : S i = ∅ := by
      by_contra ht
      exact hn (mem_filter.mpr ⟨hi',nonempty_iff_ne_empty.mpr ht⟩)
    obtain ⟨R,hr,_,he⟩ := epf_pack_max (S i) (hi i)
    rw [← he,show R = ∅ from (by simpa [hh] using hr)]
    simp)]
  have hc : (Q.card:ℝ) ≤ I.card := Nat.cast_le.mpr (card_le_card hq)
  linarith [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hL),epf_ll_one (N-u)]

end EPFClockLaw
section EPFPull
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {W : ZMod M → ℂ} {a U C D : ℝ} {d : ℕ}

lemma epf_coeff_pull (W : ZMod M → ℂ) (d x : ZMod M) :
    epfCoeff (fun t => W (d*t)) x = ∑ y, if y*d = x then epfCoeff W y else 0 := by
  let f := fun x => ∑ y, if y*d = x then epfCoeff W y else 0
  have hh : (fun t => W (d*t)) = epfHat f := by
    funext t
    rw [← epf_hat_coeff W]
    simp only [epfHat,f,sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
      (if j*d=i then epfCoeff W j else 0)*stdAddChar (i*t))]
    simp [mul_assoc]
  rw [hh,epf_coeff_hat]

lemma epf_pull_norm (W : ZMod M → ℂ) (d : ZMod M) (g : ZMod M → ℝ)
    (hg : ∀ y, 0 ≤ g y) :
    ∑ x, ‖epfCoeff (fun t => W (d*t)) x‖ * g x ≤
      ∑ y, ‖epfCoeff W y‖ * g (y*d) := by
  simp only [epf_coeff_pull]
  refine le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
    (norm_sum_le _ _) (hg x))) ?_
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_le_sum (fun y _ => by simp [apply_ite (fun x : ℂ => ‖x‖),ite_mul])

lemma epf_wt_pull (hu : 0 < U) (ha : d/U ≤ a) (x : ZMod M) :
    epfWt (1/U) (x*(d:ZMod M)) ≤ epfWt a x := by
  have h₁ := (epf_len_mul x (d:ZMod M)).trans
    (mul_le_mul_of_nonneg_left (epf_len_cast d) (epf_len_nonneg x))
  rw [epfWt,epfWt]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1/U)
  refine add_le_add le_rfl (h₂.trans ?_)
  rw [mul_comm (epfLen x),← mul_assoc,one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right ha (epf_len_nonneg _)

lemma epf_stable_pull (hu : 0 < U) (ha : d/U ≤ a)
    (h : ∑ x, ‖epfCoeff W x‖ * epfWt a x ^ 4 ≤ C) :
    epfStable U (fun t => W ((d:ZMod M)*t)) C := by
  apply epf_stable_weight hu
  refine (epf_pull_norm W d (fun x => epfWt (1/U) x ^ 4) (fun _ => by positivity)).trans ?_
  refine le_trans ?_ h
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (epf_wt_pos (by positivity) (x*(d:ZMod M))).le (epf_wt_pull hu ha x) _)
    (norm_nonneg _))

lemma epfStable.prod {ι : Type} (S : Finset ι) (V : ι → ZMod M → ℂ) (A : ι → ℝ)
    (hu : 0 < U) (hv : ∀ i ∈ S, epfStable U (V i) (A i)) :
    epfStable U (fun x => ∏ i ∈ S, V i x) (∏ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => simpa using epfStable.one U M
  | @insert a S ha ih =>
    simp only [prod_insert ha]
    exact (hv a (mem_insert_self _ _)).mul (ih fun i hi => hv i (mem_insert_of_mem hi)) hu

lemma epfStable.add {V : ZMod M → ℂ} (h : epfStable U V C) (h' : epfStable U W D)
    (hu : 0 < U) : epfStable U (fun t => V t + W t) (C+D) := by
  refine ⟨add_nonneg h.nn h'.nn,fun x => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.bound x) (h'.bound x))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have he : epfCoeff (fun t => V t + W t) y = epfCoeff V y + epfCoeff W y := by
    simp [epfCoeff,epfHat,add_mul,sum_add_distrib,add_div]
  rw [he,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (epf_env_pos hu _).le

lemma epfStable.zero (U : ℝ) (M : ℕ) [NeZero M] :
    epfStable U (fun _ : ZMod M => (0:ℂ)) 0 :=
  ⟨le_rfl,fun x => by simp [epfCoeff,epfHat]⟩

lemma epfStable.sum {ι : Type} (S : Finset ι) (V : ι → ZMod M → ℂ) (A : ι → ℝ)
    (hu : 0 < U) (hv : ∀ i ∈ S, epfStable U (V i) (A i)) :
    epfStable U (fun x => ∑ i ∈ S, V i x) (∑ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => simpa using epfStable.zero U M
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (hv a (mem_insert_self _ _)).add (ih fun i hi => hv i (mem_insert_of_mem hi)) hu

end EPFPull

section EPFFire
open Finset ZMod
open scoped Classical

variable {b t s u v N n m l R h J A D W Y i K : ℕ} {B : Finset ℕ}
    {x : epfG m}

lemma epf_digit_zero (b n : ℕ) : epfDigit b n 0 = 0 := by
  have hh : epfRound 0 = 0 := by
    unfold epfRound
    rw [Int.floor_eq_iff]
    norm_num
  simp [epfDigit,hh]

lemma epf_len_approx (x : epfG m) (q : ℕ) (z : ℤ) :
    epfLen ((q:epfG m)*x) ≤ 2^m * |q*epfAngle x-z| := by
  have hh := epf_len_zcast (M:=2^m) ((q:ℤ)*x.valMinAbs - z*(↑(2^m:ℕ)))
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,coe_valMinAbs,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,mul_zero,sub_zero] at hh
  refine hh.trans_eq ?_
  push_cast
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^m),← abs_mul,epfAngle]
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
  congr 1
  field_simp

lemma epf_silent_len (hb : 2 ≤ b) (hB : b ∈ B) (hu : u ≤ v)
    (hx : ∀ t, u ≤ t → t < v → ¬epfFires B (epfAngle x) t) :
    2^v * epfLen ((epfQ b u:epfG m)*x) ≤ (2:ℝ)^m * epfQ b u := by
  obtain ⟨z,hz⟩ := epfDigit_approx (x:=epfAngle x) (y:=0) hb hu (fun i hi hi' => by
    rw [epf_digit_zero]
    by_contra hn
    exact hx _ hi hi' ⟨b,hB,i,rfl,hn⟩)
  rw [sub_zero] at hz
  have hh := mul_le_mul_of_nonneg_left (epf_len_approx x (epfQ b u) z)
    (by positivity : 0 ≤ (2:ℝ)^v)
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)^m)])

lemma epf_digit_len (hd : epfDigit b n (epfAngle x) ≠ 0) :
    (2:ℝ)^m ≤ 4*b*epfLen (((b^n:ℕ):epfG m)*x) := by
  have hh := epf_unit_activate hd
  rw [← Nat.cast_pow,epf_unit_char] at hh
  have h₀ := hh.trans (mul_le_mul_of_nonneg_left
    (epf_char_chord (((b^n:ℕ):epfG m)*x)).2 (Nat.cast_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h₀
  push_cast at h₀ ⊢
  linarith

lemma epf_fire_scale (hb : 2 ≤ b) (hb' : b ≤ 2^J)
    (ht : u ≤ epfTime b n) (hd : epfDigit b n (epfAngle x) ≠ 0) :
    (2:ℝ)^u * 2^m ≤ 2^(J+3+epfTime b n)*epfLen ((epfQ b u:epfG m)*x) := by
  let t := epfTime b n
  let z := b^(epfQIdx b t - epfQIdx b u)
  have he : b^n = epfQ b u*z := by
    exact (epfQ_time hb n).symm.trans (epfQ_ratio b ht)
  have hz : z * 2^u ≤ 2^(t+1) := by
    rw [mul_comm]
    refine (Nat.mul_le_mul_right _ (epfQ_ge hb u)).trans ?_
    rw [← he]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hh := epf_digit_len hd
  rw [he,Nat.cast_mul,mul_comm (epfQ b u:epfG m),mul_assoc (z:epfG m)] at hh
  have h₀ := (epf_len_mul (z:epfG m) ((epfQ b u:epfG m)*x)).trans
    (mul_le_mul_of_nonneg_right (epf_len_cast _) (epf_len_nonneg _))
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have h₂ : (b:ℝ)*(z*2^u) ≤ 2^J*2^(t+1) := by exact_mod_cast Nat.mul_le_mul hb' hz
  have h₃ := mul_le_mul_of_nonneg_right h₂ (epf_len_nonneg ((epfQ b u:epfG m)*x))
  rw [pow_add] at h₃
  change _ ≤ (2:ℝ)^(J+3+t)*epfLen _
  rw [pow_add,pow_add]
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^u)]

end EPFFire

section EPFShape
open Finset ZMod
open scoped Classical

variable {b t s u v N n m l R h j p J A D W Y i K H d : ℕ} {B : Finset ℕ}
    {x : epfG m}

def epfBridgeJ (m d H : ℕ) := 2^(m-d+H)
def epfBridgeH (j p H : ℕ) := 2^(H+p+4)*j
def epfBridgeM (j p : ℕ) := (2*p+1)*j

lemma epf_bridge_j_pos (m d H : ℕ) : 0 < epfBridgeJ m d H := Nat.two_pow_pos _
lemma epf_bridge_h_pos (p H : ℕ) (hj : 0 < j) : 0 < epfBridgeH j p H :=
  Nat.mul_pos (Nat.two_pow_pos _) hj

lemma epf_bridge_margin (p : ℕ) (hj : 0 < j) :
    2*epfBridgeM j p+1 ≤ 2^(p+3)*j := by
  have hp := p.lt_two_pow_self
  unfold epfBridgeM
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_right j hp]

lemma epf_bridge_width (p H : ℕ) (hj : 0 < j) :
    epfBridgeH j p H + 2*epfBridgeM j p + 1 ≤ 2^(H+p+5)*j := by
  have h₀ := (epf_bridge_margin p hj).trans (Nat.mul_le_mul_right j
    (Nat.pow_le_pow_right (by decide) (by omega : p+3 ≤ H+p+4)))
  unfold epfBridgeH
  rw [pow_succ' 2 (H+p+4)]
  linarith

lemma epf_bridge_right (p H : ℕ) (hj : 0 < j) :
    epfBridgeH j p H + 2*epfBridgeM j p+1 + (epfBridgeH j p H+epfBridgeM j p) +
    (epfBridgeH j p H+2*p*j) ≤ 2^(H+p+7)*j := by
  have h₀ := epf_bridge_width p H hj
  rw [show H+p+7 = (H+p+5)+2 by omega,pow_add]
  unfold epfBridgeM at *
  linarith [Nat.zero_le (p*j),show 0 ≤ epfBridgeH j p H from Nat.zero_le _]

lemma epf_bridge_fits (h : 2*H+p+5 ≤ d) (hd : d ≤ m) :
    let j := epfBridgeJ m d H
    epfBridgeH j p H + 2*epfBridgeM j p + 1 ≤ 2^m := by
  refine (epf_bridge_width p H (epf_bridge_j_pos _ _ _)).trans ?_
  unfold epfBridgeJ
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma epf_bridge_mass (p H : ℕ) (hj : 0 < j) :
    (2*(epfBridgeM j p:ℝ)+1)/(2*(epfBridgeH j p H:ℝ)) ≤ 1/2^H := by
  have hp := epf_bridge_h_pos p H hj
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₁ := Nat.mul_le_mul_right (2^H) (epf_bridge_margin p hj)
  have he : (2*epfBridgeM j p+1)*2^H ≤ 2*epfBridgeH j p H := by
    refine h₁.trans ?_
    rw [epfBridgeH,pow_add,pow_add,pow_add]
    linarith [Nat.zero_le (2^p*j*2^H)]
  exact_mod_cast he

noncomputable def epfBridge (m d H p : ℕ) : epfG m → ℂ :=
  let j := epfBridgeJ m d H
  epfBump (epfBridgeH j p H) j (2*p) (epfBridgeM j p)

lemma epf_bridge_one (h : 2*H+p+5 ≤ d) (hd : d ≤ m)
    (hx : epfLen x ≤ epfBridgeJ m d H) : epfBridge m d H p x = 1 := by
  let j := epfBridgeJ m d H
  have hj : 0 < j := epf_bridge_j_pos _ _ _
  apply epfBump_one (epf_bridge_h_pos p H hj) hj (epf_bridge_fits h hd)
  rw [epfBridgeM]
  push_cast
  change epfLen x ≤ j at hx
  linarith

lemma epf_bridge_support (hx : epfBridge m d H p x ≠ 0) :
    epfLen x ≤ (2:ℝ)^(m-d+2*H+p+7) := by
  let j := epfBridgeJ m d H
  have hj : 0 < j := epf_bridge_j_pos _ _ _
  have hh := epfBump_support hx
  have hp := epf_bridge_right p H hj
  rw [show (2:ℝ)^(m-d+2*H+p+7) = 2^(H+p+7)*j by
    unfold j epfBridgeJ
    push_cast
    rw [← pow_add]; congr 1; omega]
  exact hh.trans (by exact_mod_cast hp)

end EPFShape

section EPFScaleBridge
open Finset ZMod
open scoped Classical

variable {b t s u v N n m l R h j p J A D W Y i K H d : ℕ} {B : Finset ℕ}
    {x : epfG m}

lemma epf_bridge_scale (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ v) (hv : v ≤ N)
    (hm : v ≤ m) (hh : J ≤ H) :
    (epfQ b u:ℝ)/2^N ≤ 1/2^(H-J) * ((epfBridgeJ m (v-u) H:ℝ)/2^m) := by
  have h₁ : epfQ b u ≤ 2^(J+u) := by
    rw [pow_add]
    exact (epfQ_lt hb u).le.trans (Nat.mul_le_mul_right _ hb')
  unfold epfBridgeJ
  push_cast
  field_simp
  have h₂ : (epfQ b u:ℝ) * 2^m * 2^(H-J) ≤ 2^(m-(v-u)+H)*2^N := by
    have hh' : (epfQ b u:ℝ) ≤ 2^(J+u) := by exact_mod_cast h₁
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh'
      (by positivity)) (by positivity)) ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

lemma epf_bridge_weight (h : 2*H+2+5 ≤ d) (hd : d ≤ m) (hh : J ≤ H) :
    ∑ y : epfG m, ‖epfCoeff (epfBridge m d H 2) y‖ *
      epfWt (1/2^(H-J)*((epfBridgeJ m d H:ℝ)/2^m)) y ^ 4 ≤
      Real.exp (5*(1/2^(H-J))) := by
  let c := (1:ℝ)/2^(H-J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := by
    unfold c
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hj := epf_bridge_j_pos m d H
  have hw := epfBump_weight (2^m) hc hc' (epf_bridge_h_pos 2 H hj) hj (epf_bridge_fits h hd) 2
  rw [Nat.cast_pow,Nat.cast_ofNat] at hw
  refine hw.trans ?_
  have h₁ := epf_bridge_mass 2 H hj
  have h₂ : 1/2^H ≤ c :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₃ : 1+c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  refine le_trans (mul_le_mul (le_trans (add_le_add_right (h₁.trans h₂) 1) h₃)
    (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  change c + ((2*2:ℕ):ℝ)*c ≤ 5*c
  push_cast
  linarith

lemma epf_bridge_stable (hb : 2 ≤ b) (hb' : b ≤ 2^J) (hu : u ≤ v) (hv : v ≤ N)
    (hm : v ≤ m) (hh : J ≤ H) (h : 2*H+2+5 ≤ v-u) :
    epfStable (2^N) (fun x : epfG m => epfBridge m (v-u) H 2 ((epfQ b u:epfG m)*x))
      (Real.exp (5*(1/2^(H-J)))) := by
  exact epf_stable_pull (by positivity) (epf_bridge_scale hb hb' hu hv hm hh)
    (epf_bridge_weight h (by omega) hh)

end EPFScaleBridge

section EPFAlarm
open Finset ZMod
open scoped Classical

variable {b t s u v N n m l R h j p J A D W Y i K H d : ℕ} {B : Finset ℕ}
    {x : epfG m}

def epfBounded (B : Finset ℕ) (J : ℕ) : Prop := ∀ b ∈ B, 2 ≤ b ∧ b ≤ 2^J

lemma epfModel.bounded {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : ∃ J, epfBounded B J := by
  refine ⟨B.sup id,fun b h => ⟨hb.radix _ h,?_⟩⟩
  exact (le_sup (f:=id) h).trans (B.sup id).lt_two_pow_self.le

lemma epf_alarm_one (hb : 2 ≤ b) (hb' : b ≤ 2^H) (hB : b ∈ B)
    (hu : u ≤ v) (hv : v ≤ m) (h : 2*H+p+5 ≤ v-u)
    (hx : ∀ t, u ≤ t → t < v → ¬epfFires B (epfAngle x) t) :
    epfBridge m (v-u) H p ((epfQ b u:epfG m)*x) = 1 := by
  apply epf_bridge_one h (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^v)
  refine (epf_silent_len hb hB hu hx).trans ?_
  have h₁ : (epfQ b u:ℝ) ≤ 2^(H+u) := by
    rw [pow_add]
    exact_mod_cast (epfQ_lt hb u).le.trans (Nat.mul_le_mul_right _ hb')
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  unfold epfBridgeJ
  push_cast
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma epf_alarm_fire (hb : 2 ≤ b) (hb' : b ≤ 2^H) (hv : v ≤ m)
    (ht : u ≤ epfTime b n) (ht' : epfTime b n < v)
    (hd : epfDigit b n (epfAngle x) ≠ 0)
    (hx : epfBridge m (v-u) H p ((epfQ b u:epfG m)*x) ≠ 0) :
    v ≤ epfTime b n + (3*H+p+10) := by
  have hh := (epf_fire_scale hb hb' ht hd).trans
    (mul_le_mul_of_nonneg_left (epf_bridge_support hx) (by positivity))
  rw [← pow_add,← pow_add] at hh
  have h₀ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh
  omega

noncomputable def epfAlarm (B : Finset ℕ) (m H u v : ℕ) (x : epfG m) :=
  if 2*H+7 ≤ v-u then
    ∏ b ∈ B, epfBridge m (v-u) H 2 ((epfQ b u:epfG m)*x)
  else 1

structure epfMonitor (B : Finset ℕ) (m R : ℕ) (η : ℝ)
    (w : ℕ → ℕ → epfG m → ℂ) : Prop where
  cost : 0 ≤ η
  radius : 1 ≤ R
  silent : ∀ u v, u ≤ v → v ≤ m → ∀ x : epfG m,
    (∀ t, u ≤ t → t < v → ¬epfFires B (epfAngle x) t) → w u v x = 1
  pass : ∀ u v, v ≤ m → ∀ x : epfG m, w u v x ≠ 0 →
    ∀ t, u ≤ t → t < v → epfFires B (epfAngle x) t → v ≤ t+R
  stable : ∀ u v, u ≤ v → v ≤ m → ∀ N ≥ v, epfStable (2^N) (w u v) (Real.exp η)

lemma epf_alarm (hb : epfBounded B J) (hh : J ≤ H) (m : ℕ) :
    epfMonitor B m (3*H+12) (B.card*(5*(1/2^(H-J)))) (epfAlarm B m H) := by
  refine ⟨by positivity,by omega,?_,?_,?_⟩
  · intro u v hu hv x hx
    unfold epfAlarm
    split
    next ht =>
      exact prod_eq_one fun b h => epf_alarm_one (hb _ h).1
        ((hb _ h).2.trans (Nat.pow_le_pow_right (by decide) hh)) h hu hv ht hx
    exact rfl
  · intro u v hv x hx t ht ht' h
    obtain ⟨b,hb',n,rfl,hd⟩ := h
    unfold epfAlarm at hx
    split at hx
    next h =>
      have hn := (prod_ne_zero_iff.mp hx) b hb'
      exact epf_alarm_fire (hb _ hb').1 ((hb _ hb').2.trans
        (Nat.pow_le_pow_right (by decide) hh)) hv ht ht' hd hn
    next => omega
  · intro u v hu hv N hn
    unfold epfAlarm
    by_cases h : 2*H+7 ≤ v-u
    · simp only [if_pos h]
      have hp := epfStable.prod B
        (fun b => fun x : epfG m => epfBridge m (v-u) H 2 ((epfQ b u:epfG m)*x))
        (fun _ => Real.exp (5*(1/2^(H-J)))) (by positivity : 0 < (2:ℝ)^N)
        (fun b h' => epf_bridge_stable (hb _ h').1 (hb _ h').2 hu hn hv hh h)
      simpa only [prod_const,← Real.exp_nat_mul] using hp
    · simp only [if_neg h]
      exact (epfStable.one _ _).mono (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

end EPFAlarm

section EPFScout
open Finset
open scoped Classical

structure epfScheme (B : Finset ℕ) (m : ℕ) where
  experts : Finset (Finset ℕ)
  R : ℕ
  η : ℝ
  w : ℕ → ℕ → epfG m → ℂ
  monitor : epfMonitor B m R η w
  penalty : ℝ
  penalty_pos : 0 < penalty
  threshold : ℝ
  threshold_pos : 0 < threshold
  dropRate : ℝ
  drop_pos : 0 < dropRate
  drop : (R+1)*threshold ≤ Real.exp (-dropRate)

structure epfScout (m : ℕ) where
  left : ℕ
  positive : Finset ℕ
  weight : Finset ℕ → ℝ
  coef : epfG m → ℂ

variable {B : Finset ℕ} {a s t u v i m N : ℕ}
    (P : epfScheme B m) (X : epfScout m)

noncomputable def epfScheme.rate (P : epfScheme B m) :=
  P.threshold*(1-Real.exp (-P.penalty))

lemma epfScheme.rate_pos (P : epfScheme B m) : 0 < P.rate :=
  mul_pos P.threshold_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr P.penalty_pos)))

noncomputable def epfScheme.total (P : epfScheme B m) (X : epfScout m) :=
  ∑ V ∈ P.experts, X.weight V

noncomputable def epfScheme.backing (P : epfScheme B m) (X : epfScout m) (t : ℕ) :=
  ∑ V ∈ P.experts, if t ∈ V then X.weight V else 0

def epfScheme.vote (P : epfScheme B m) (X : epfScout m) (t : ℕ) :=
  P.threshold*P.total X ≤ P.backing X t

def epfScheme.meets (P : epfScheme B m) (X : epfScout m) (t : ℕ) (V : Finset ℕ) :=
  ∃ i ∈ V, X.left ≤ i ∧ i ≤ t ∧ t ≤ i+P.R

noncomputable def epfScout.start (m a : ℕ) : epfScout m where
  left := a
  positive := ∅
  weight := fun _ => 1
  coef := fun _ => 1

noncomputable def epfScheme.advance (P : epfScheme B m) (X : epfScout m) (t : ℕ)
    (drop : Bool) : epfScout m :=
  if P.vote X t then
    { left := t+1
      positive := insert t X.positive
      weight := fun V => if drop then 0 else X.weight V * (if t ∈ V then Real.exp (-P.penalty) else 1)
      coef := fun x => if drop then 0 else X.coef x * P.w X.left t x }
  else if drop then
    { left := t+1
      positive := X.positive
      weight := fun V => if P.meets X t V then X.weight V else 0
      coef := fun x => X.coef x * (P.w X.left t x - P.w X.left (t+1) x) }
  else X

noncomputable def epfScheme.finished (P : epfScheme B m) (X : epfScout m) (t : ℕ) (x : epfG m) :=
  X.coef x * P.w X.left t x

lemma epfScheme.split (ht : t < m) (x : epfG m) :
    P.finished (P.advance X t false) (t+1) x + P.finished (P.advance X t true) (t+1) x =
      P.finished X t x := by
  have hh := P.monitor.silent (t+1) (t+1) le_rfl ht x (fun _ _ _ => by omega)
  by_cases hv : P.vote X t
  · simp [epfScheme.finished,epfScheme.advance,hv,hh]
  simp [epfScheme.finished,epfScheme.advance,hv,hh]
  ring

lemma epfScheme.backing_nonneg (hw : ∀ V, 0 ≤ X.weight V) (t : ℕ) : 0 ≤ P.backing X t :=
  sum_nonneg fun V _ => by split; exact hw V; exact le_rfl

lemma epfScheme.total_nonneg (hw : ∀ V, 0 ≤ X.weight V) : 0 ≤ P.total X :=
  sum_nonneg fun V _ => hw V

end EPFScout

section EPFAgenda
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N : ℕ} {D E : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m)

noncomputable def epfScheme.state (P : epfScheme B m) (a : ℕ) (D : Finset ℕ) :
    ℕ → epfScout m
  | 0 => epfScout.start m a
  | t+1 => if a ≤ t then P.advance (P.state a D t) t (decide (t ∈ D))
    else epfScout.start m a

lemma epfScheme.initial (a : ℕ) (D : Finset ℕ) :
    P.state a D a = epfScout.start m a := by
  cases a <;> simp [epfScheme.state]

lemma epfScheme.state_succ (D : Finset ℕ) (h : a ≤ t) :
    P.state a D (t+1) = P.advance (P.state a D t) t (decide (t ∈ D)) := by
  rw [epfScheme.state,if_pos h]

lemma epfScheme.causal (a : ℕ) (h : ∀ i < t, i ∈ D ↔ i ∈ E) :
    P.state a D t = P.state a E t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [epfScheme.state,epfScheme.state,
      ih (fun i hi => h i (by omega)),decide_eq_decide.mpr (h _ (by omega : t < t+1))]

lemma epfScheme.no_drop (h : a ≤ t) (hd : D ⊆ Ico a t) :
    P.state a D (t+1) = P.advance (P.state a D t) t false := by
  have hn : t ∉ D := fun ht => (mem_Ico.mp (hd ht)).2.false
  rw [P.state_succ D h,decide_eq_false hn]

lemma epfScheme.has_drop (h : a ≤ t) (D : Finset ℕ) :
    P.state a (insert t D) (t+1) = P.advance (P.state a D t) t true := by
  have hh : P.state a (insert t D) t = P.state a D t :=
    P.causal a (fun i hi => by simp [hi.ne])
  rw [P.state_succ _ h,hh,decide_eq_true (mem_insert_self _ _)]

noncomputable def epfScheme.test (P : epfScheme B m) (a t : ℕ) (D : Finset ℕ) :=
  P.finished (P.state a D t) t

lemma epfScheme.sum (ha : a ≤ t) (ht : t ≤ m) (x : epfG m) :
    ∑ D ∈ (Ico a t).powerset, P.test a t D x = 1 := by
  induction t,ha using Nat.le_induction with
  | base =>
    have hh := P.monitor.silent a a le_rfl ht x (fun _ _ _ => by omega)
    simp [epfScheme.test,P.initial,epfScout.start,epfScheme.finished,hh]
  | succ t ha ih =>
    rw [Ico_add_one_right_eq_Icc,← Ico_insert_right ha,sum_powerset_insert (by simp : t ∉ Ico a t),
      ← sum_add_distrib,← ih (by omega)]
    apply sum_congr rfl
    intro D hd
    unfold epfScheme.test
    rw [P.no_drop ha (mem_powerset.mp hd),P.has_drop ha]
    exact P.split _ ht x

end EPFAgenda

section EPFHalo
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m)

def epfForward (R : ℕ) (D : Finset ℕ) := D.biUnion fun t => Icc t (t+R)
def epfBackward (R : ℕ) (D : Finset ℕ) := D.biUnion fun t => Icc (t-R) t

lemma epf_forward_card (R : ℕ) (D : Finset ℕ) : (epfForward R D).card ≤ D.card*(R+1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => by rw [Nat.card_Icc]; omega

lemma epf_backward_card (R : ℕ) (D : Finset ℕ) : (epfBackward R D).card ≤ D.card*(R+1) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => by rw [Nat.card_Icc]; omega

lemma epf_forward_mem : t ∈ epfForward R D ↔ ∃ z ∈ D, z ≤ t ∧ t ≤ z+R :=
  by simp [epfForward]

lemma epf_backward_mem : t ∈ epfBackward R D ↔ ∃ z ∈ D, t ≤ z ∧ z ≤ t+R :=
  by simp [epfBackward,Nat.sub_le_iff_le_add,and_comm]

lemma epf_backward_mono (h : D ⊆ E) (R : ℕ) : epfBackward R D ⊆ epfBackward R E := by
  intro t ht
  obtain ⟨z,hz,hh⟩ := epf_backward_mem.mp ht
  exact epf_backward_mem.mpr ⟨z,h hz,hh⟩

end EPFHalo

section EPFBank
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m)

def epfScheme.quiet (P : epfScheme B m) (X : epfScout m) (t : ℕ) :=
  ∀ s, X.left ≤ s → s < t → ¬P.vote X s

lemma epfScheme.positive_loss (h : P.vote X t) (hw : ∀ V, 0 ≤ X.weight V) :
    P.total (P.advance X t false) ≤ P.total X * Real.exp (-P.rate) := by
  have he : P.total (P.advance X t false) =
      P.total X - P.backing X t*(1-Real.exp (-P.penalty)) := by
    unfold epfScheme.total epfScheme.backing
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro V _
    simp only [epfScheme.advance,if_pos h,Bool.false_eq_true,if_false]
    split <;> ring
  have hr := Real.add_one_le_exp (-P.rate)
  have hc : 0 ≤ 1-Real.exp (-P.penalty) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.penalty_pos.le))
  have h₁ := mul_le_mul_of_nonneg_right (show P.threshold*P.total X ≤ P.backing X t from h) hc
  have h₂ := mul_le_mul_of_nonneg_left hr (P.total_nonneg X hw)
  unfold epfScheme.rate at *
  linarith

lemma epfScheme.drop_loss (h : ¬P.vote X t) (hq : P.quiet X t) (hw : ∀ V, 0 ≤ X.weight V) :
    P.total (P.advance X t true) ≤ P.total X * Real.exp (-P.dropRate) := by
  let I := Icc (max X.left (t-P.R)) t
  have hh (i) (hi : i ∈ I) : P.backing X i ≤ P.threshold*P.total X := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hn : ¬P.vote X i := by
      rcases hu.eq_or_lt with rfl|hu
      · exact h
      exact hq _ (by omega) hu
    exact le_of_not_ge hn
  have hs : P.total (P.advance X t true) ≤ ∑ i ∈ I, P.backing X i := by
    unfold epfScheme.backing
    rw [sum_comm]
    apply sum_le_sum
    intro V _
    simp only [epfScheme.advance,if_neg h,if_true]
    split
    next ht =>
      obtain ⟨i,hi,hx,ht',ht''⟩ := ht
      refine le_trans (b:=if i ∈ V then X.weight V else 0) (by simp [hi]) ?_
      exact single_le_sum (f:=fun i => if i ∈ V then X.weight V else 0)
        (fun i _ => by split; exact hw _; exact le_rfl) (mem_Icc.mpr ⟨by omega,ht'⟩)
    next => exact sum_nonneg (fun _ _ => by split; exact hw _; exact le_rfl)
  have hi : I.card ≤ P.R+1 := by unfold I; rw [Nat.card_Icc]; omega
  have h₁ := hs.trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (P.total X)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (P.total_nonneg X hw))
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) P.threshold_pos.le) P.drop

lemma epfScheme.advance_nn (hw : ∀ V, 0 ≤ X.weight V) (t : ℕ) (j : Bool) :
    ∀ V, 0 ≤ (P.advance X t j).weight V := by
  intro V
  have hh := hw V
  unfold epfScheme.advance
  split
  · simp only
    split
    · exact le_rfl
    split <;> positivity
  split
  · simp only
    split <;> positivity
  exact hh

end EPFBank

section EPFFunds
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m)

structure epfFunds (P : epfScheme B m) (X : epfScout m) (a t : ℕ) (D : Finset ℕ) : Prop where
  init : a ≤ X.left
  place : X.left ≤ t
  slots : X.positive ⊆ Ico a t
  quiet : P.quiet X t
  nn : ∀ V, 0 ≤ X.weight V
  held : ∀ V, 0 < X.weight V → D ⊆ epfForward P.R V
  value : P.total X ≤ P.experts.card *
    Real.exp (-(P.rate*X.positive.card+P.dropRate*D.card))

lemma epf_funds_start (a : ℕ) : epfFunds P (epfScout.start m a) a a ∅ := by
  refine ⟨le_rfl,le_rfl,empty_subset _,?_,fun _ => zero_le_one,
    fun _ _ => empty_subset _,?_⟩
  · intro s hs hs'
    exact False.elim (hs'.not_ge hs)
  simp [epfScheme.total,epfScout.start]

lemma epf_insert_slots (h : X.positive ⊆ Ico a t) (ha : a ≤ t) :
    insert t X.positive ⊆ Ico a (t+1) := by
  intro i hi
  rw [mem_Ico]
  rcases mem_insert.mp hi with rfl|hh
  · omega
  obtain ⟨_,_⟩ := mem_Ico.mp (h hh)
  omega

variable {X P}

lemma epfFunds.no (h : epfFunds P X a t D) :
    epfFunds P (P.advance X t false) a (t+1) D := by
  have ha := h.init.trans h.place
  by_cases hv : P.vote X t
  · have hh := P.positive_loss X hv h.nn
    refine ⟨?_,?_,?_,?_,P.advance_nn X h.nn _ _,?_,?_⟩
    · simpa [epfScheme.advance,hv] using ha.trans (Nat.le_succ t)
    · simp [epfScheme.advance,hv]
    · simpa [epfScheme.advance,hv] using epf_insert_slots X h.slots ha
    · intro s hs hs'
      simp only [epfScheme.advance,hv,if_true] at hs
      omega
    · intro V hV
      apply h.held
      simp only [epfScheme.advance,hv,if_true,Bool.false_eq_true,if_false] at hV
      exact pos_of_mul_pos_left hV (by split <;> positivity)
    · have hnot : t ∉ X.positive := fun ht => (mem_Ico.mp (h.slots ht)).2.false
      refine hh.trans ((mul_le_mul_of_nonneg_right h.value (Real.exp_pos _).le).trans_eq ?_)
      simp only [epfScheme.advance,hv,if_true,card_insert_of_notMem hnot,
        Nat.cast_add,Nat.cast_one,mul_assoc (P.experts.card:ℝ),← Real.exp_add]
      congr 2
      ring
  have hh : P.advance X t false = X := by simp [epfScheme.advance,hv]
  rw [hh]
  refine ⟨h.init,h.place.trans (Nat.le_succ _),?_,?_,h.nn,h.held,h.value⟩
  · intro i hi
    obtain ⟨_,_⟩ := mem_Ico.mp (h.slots hi)
    exact mem_Ico.mpr (by omega)
  intro s hs hs'
  rcases Nat.eq_or_lt_of_le (show s ≤ t by omega) with rfl|hs''
  · exact hv
  exact h.quiet s hs hs''

lemma epfFunds.yes (h : epfFunds P X a t D) (ht : t ∉ D) :
    epfFunds P (P.advance X t true) a (t+1) (insert t D) := by
  have ha := h.init.trans h.place
  have hl : (P.advance X t true).left = t+1 := by unfold epfScheme.advance; split <;> rfl
  refine ⟨by rw [hl]; omega,hl.le,?_,?_,P.advance_nn X h.nn _ _,?_,?_⟩
  · unfold epfScheme.advance
    split
    · exact epf_insert_slots X h.slots ha
    intro i hi
    change i ∈ X.positive at hi
    obtain ⟨_,_⟩ := mem_Ico.mp (h.slots hi)
    exact mem_Ico.mpr (by omega)
  · intro s hs hs'
    omega
  · intro V hV
    by_cases hv : P.vote X t
    · simp [epfScheme.advance,hv] at hV
    simp only [epfScheme.advance,hv,if_false,if_true] at hV
    split at hV
    next ht =>
      obtain ⟨i,hi,_,h₁,h₂⟩ := ht
      exact insert_subset (epf_forward_mem.mpr ⟨i,hi,h₁,h₂⟩) (h.held _ hV)
    next => linarith
  by_cases hv : P.vote X t
  · simp only [epfScheme.total,epfScheme.advance,hv,if_true,sum_const_zero]
    positivity
  have hh := P.drop_loss X hv h.quiet h.nn
  refine hh.trans ((mul_le_mul_of_nonneg_right h.value (Real.exp_pos _).le).trans_eq ?_)
  simp only [epfScheme.advance,hv,if_false,if_true,card_insert_of_notMem ht,
    Nat.cast_add,Nat.cast_one,mul_assoc (P.experts.card:ℝ),← Real.exp_add]
  congr 2
  ring

lemma epfScheme.substrate (P : epfScheme B m) (ha : a ≤ t) (hd : D ⊆ Ico a t) :
    epfFunds P (P.state a D t) a t D := by
  induction t,ha using Nat.le_induction generalizing D with
  | base =>
    rw [show D = ∅ by simpa using hd,P.initial]
    exact epf_funds_start P _
  | succ t ht ih =>
    rw [Ico_add_one_right_eq_Icc,← Ico_insert_right ht] at hd
    by_cases hh : t ∈ D
    · have hs : D.erase t ⊆ Ico a t := by
        intro i hi
        exact (mem_insert.mp (hd (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      rw [← insert_erase hh,P.has_drop ht]
      exact (ih hs).yes (notMem_erase _ _)
    · have hs : D ⊆ Ico a t := by
        intro i hi
        exact (mem_insert.mp (hd hi)).resolve_left (by rintro rfl; contradiction)
      rw [P.no_drop ht hs]
      exact (ih hs).no

end EPFFunds

section EPFExpert
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m) {x : epfG m}

lemma epfScheme.fold {Q : ℕ → Finset ℕ → epfScout m → Prop}
    (ha : a ≤ t) (hd : D ⊆ Ico a t)
    (base : Q a ∅ (epfScout.start m a))
    (no : ∀ s, a ≤ s → s < t → ∀ D ⊆ Ico a s, ∀ X, epfFunds P X a s D →
      Q s D X → Q (s+1) D (P.advance X s false))
    (yes : ∀ s, a ≤ s → s < t → ∀ D ⊆ Ico a s, ∀ X, epfFunds P X a s D →
      Q s D X → Q (s+1) (insert s D) (P.advance X s true)) :
    Q t D (P.state a D t) := by
  induction t,ha using Nat.le_induction generalizing D with
  | base =>
    rw [show D = ∅ by simpa using hd,P.initial]
    exact base
  | succ t ht ih =>
    rw [Ico_add_one_right_eq_Icc,← Ico_insert_right ht] at hd
    have hh (D : Finset ℕ) (hD : D ⊆ Ico a t) : Q t D (P.state a D t) :=
      ih hD (fun s hs hs' => no s hs (by omega)) (fun s hs hs' => yes s hs (by omega))
    by_cases h : t ∈ D
    · have hs : D.erase t ⊆ Ico a t := by
        intro i hi
        exact (mem_insert.mp (hd (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
      rw [← insert_erase h,P.has_drop ht]
      exact yes t ht (Nat.lt_succ_self _) _ hs _ (P.substrate ht hs) (hh _ hs)
    · have hs : D ⊆ Ico a t := by
        intro i hi
        exact (mem_insert.mp (hd hi)).resolve_left (by rintro rfl; contradiction)
      rw [P.no_drop ht hs]
      exact no t ht (Nat.lt_succ_self _) _ hs _ (P.substrate ht hs) (hh _ hs)

lemma epfScheme.drop_event (h : X.left ≤ t) (ht : t < m)
    (hx : P.w X.left t x - P.w X.left (t+1) x ≠ 0) :
    ∃ i, X.left ≤ i ∧ i ≤ t ∧ t ≤ i+P.R ∧ epfFires B (epfAngle x) i := by
  by_contra! hh
  have he (i) (hi : X.left ≤ i) (hi' : i < t+1) : ¬epfFires B (epfAngle x) i := by
    intro hn
    by_cases hu : t ≤ i+P.R
    · exact hh _ hi (by omega) hu hn
    apply hx
    rw [show P.w X.left t x = 0 by
      by_contra hn'
      have := P.monitor.pass _ _ ht.le x hn' i hi (by omega) hn
      omega]
    rw [show P.w X.left (t+1) x = 0 by
      by_contra hn'
      have := P.monitor.pass _ _ ht x hn' i hi hi' hn
      omega]
    exact sub_self _
  apply hx
  rw [P.monitor.silent _ _ h ht.le x (fun i hi hi' => he _ hi (by omega)),
    P.monitor.silent _ _ (by omega : X.left ≤ t+1) ht x he,sub_self]

lemma epfScheme.expert (ha : a ≤ t) (hd : D ⊆ Ico a t)
    (ht : t ≤ m) (hv : epfSupport B a t (epfAngle x) ⊆ V)
    (hx : P.test a t D x ≠ 0) :
    Real.exp (-P.penalty*V.card) ≤ (P.state a D t).weight V := by
  let Q := fun s (_ : Finset ℕ) (X : epfScout m) =>
    X.coef x ≠ 0 → Real.exp (-P.penalty*epfCount V a s) ≤ X.weight V
  have he (s) (hs : a ≤ s) :
      Real.exp (-P.penalty*epfCount V a (s+1)) = Real.exp (-P.penalty*epfCount V a s) *
        (if s ∈ V then Real.exp (-P.penalty) else 1) := by
    rw [← epf_count_add V hs (Nat.le_succ s),epf_count_step,epfAt,mul_add,Real.exp_add]
    split <;> simp
  have hm (s) (hs : a ≤ s) :
      Real.exp (-P.penalty*epfCount V a (s+1)) ≤ Real.exp (-P.penalty*epfCount V a s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (epf_count_mono_right V a (Nat.le_succ _)) (neg_nonpos.mpr P.penalty_pos.le))
  have hh : Q t D (P.state a D t) := by
    apply P.fold ha hd
    · simp [Q,epfScout.start,epf_count_sum]
    · intro s hs hs' D hd X hX ih h
      by_cases hw : P.vote X s
      · simp only [epfScheme.advance,if_pos hw,Bool.false_eq_true,if_false] at h ⊢
        rw [he s hs]
        exact mul_le_mul_of_nonneg_right (ih (mul_ne_zero_iff.mp h).1) (by split <;> positivity)
      simp only [epfScheme.advance,if_neg hw,Bool.false_eq_true,if_false] at h ⊢
      exact (hm s hs).trans (ih h)
    intro s hs hs' D hd X hX ih h
    by_cases hw : P.vote X s
    · simp [epfScheme.advance,hw] at h
    simp only [epfScheme.advance,if_neg hw,if_true] at h ⊢
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := P.drop_event X hX.place (hs'.trans_le ht) (mul_ne_zero_iff.mp h).2
    have hu := hv (mem_filter.mpr ⟨mem_Ico.mpr ⟨hX.init.trans hi,by omega⟩,h₃⟩)
    rw [if_pos (show P.meets X s V from ⟨i,hu,hi,h₁,h₂⟩)]
    exact (hm s hs).trans (ih (mul_ne_zero_iff.mp h).1)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (epf_count_card V a t)
    (neg_nonpos.mpr P.penalty_pos.le))).trans (hh (mul_ne_zero_iff.mp hx).1)

end EPFExpert

section EPFForecast
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m) {x : epfG m}

noncomputable def epfScheme.board (P : epfScheme B m) (a t : ℕ) (D : Finset ℕ) :=
  epfSlice (epfBackward P.R (insert t ((P.state a D t).positive ∪ D))) a t

lemma epfScheme.board_sub (a t : ℕ) (D : Finset ℕ) : P.board a t D ⊆ Ico a t :=
  filter_subset _ _

lemma epfScheme.board_card (a t : ℕ) (D : Finset ℕ) : (P.board a t D).card ≤
    ((P.state a D t).positive.card+D.card+1)*(P.R+1) := by
  have hh : P.board a t D ⊆ epfBackward P.R (insert t ((P.state a D t).positive ∪ D)) :=
    fun _ ht => (epf_slice_mem.mp ht).2.2
  exact (card_le_card hh).trans ((epf_backward_card _ _).trans
    (Nat.mul_le_mul_right _ ((card_insert_le t _).trans (Nat.add_le_add_right
      (card_union_le _ _) 1))))

lemma epfScheme.drop_cover (h : X.left ≤ t) (ht : t < m)
    (hx : P.w X.left t x - P.w X.left (t+1) x ≠ 0)
    (hi : X.left ≤ i) (hi' : i ≤ t) (he : epfFires B (epfAngle x) i) : t ≤ i+P.R := by
  rcases hi'.eq_or_lt with rfl|h'
  · omega
  by_cases hn : P.w X.left t x ≠ 0
  · exact P.monitor.pass _ _ ht.le x hn _ hi h' he
  have hh : P.w X.left (t+1) x ≠ 0 := by
    intro ht'
    exact hx (by simp [not_not.mp hn,ht'])
  exact (Nat.le_succ _).trans (P.monitor.pass _ _ ht x hh _ hi (by omega) he)

lemma epfScheme.board_support (ha : a ≤ t) (hd : D ⊆ Ico a t)
    (ht : t ≤ m) (hx : P.test a t D x ≠ 0) : epfSupport B a t (epfAngle x) ⊆ P.board a t D := by
  let Q := fun (_ : ℕ) (D : Finset ℕ) (X : epfScout m) =>
    X.coef x ≠ 0 → ∀ i, a ≤ i → i < X.left → epfFires B (epfAngle x) i →
      i ∈ epfBackward P.R (X.positive ∪ D)
  have hh : Q t D (P.state a D t) := by
    apply P.fold ha hd
    · intro _ _ hi hi'
      exact False.elim (hi'.not_ge hi)
    · intro s hs hs' D hd X hX ih h i hi hi' he
      by_cases hw : P.vote X s
      · simp only [epfScheme.advance,if_pos hw,Bool.false_eq_true,if_false] at h hi' ⊢
        rcases lt_or_ge i X.left with hl|hl
        · exact epf_backward_mono (union_subset_union (subset_insert _ _) (Subset.refl D)) _
            (ih (mul_ne_zero_iff.mp h).1 i hi hl he)
        rcases Nat.eq_or_lt_of_le (show i ≤ s by omega) with rfl|hsi
        · exact epf_backward_mem.mpr ⟨i,mem_union_left _ (mem_insert_self _ _),le_rfl,by omega⟩
        exact epf_backward_mem.mpr ⟨s,mem_union_left _ (mem_insert_self _ _),hsi.le,
          P.monitor.pass _ _ (hs'.le.trans ht) x (mul_ne_zero_iff.mp h).2 i hl hsi he⟩
      simp only [epfScheme.advance,if_neg hw,Bool.false_eq_true,if_false] at h hi' ⊢
      exact ih h i hi hi' he
    intro s hs hs' D hd X hX ih h i hi hi' he
    by_cases hw : P.vote X s
    · simp [epfScheme.advance,hw] at h
    simp only [epfScheme.advance,if_neg hw,if_true] at h hi' ⊢
    rcases lt_or_ge i X.left with hl|hl
    · exact epf_backward_mono (union_subset_union (Subset.refl _) (subset_insert _ _)) _
        (ih (mul_ne_zero_iff.mp h).1 i hi hl he)
    exact epf_backward_mem.mpr ⟨s,mem_union_right _ (mem_insert_self _ _),by omega,
      P.drop_cover X hX.place (hs'.trans_le ht) (mul_ne_zero_iff.mp h).2 hl (by omega) he⟩
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  refine epf_slice_mem.mpr ⟨hl,hu,?_⟩
  rcases lt_or_ge i (P.state a D t).left with h|h
  · exact epf_backward_mono (subset_insert _ _) _ (hh (mul_ne_zero_iff.mp hx).1 i hl h he)
  exact epf_backward_mem.mpr ⟨t,mem_insert_self _ _,hu.le,
    P.monitor.pass _ _ ht x (mul_ne_zero_iff.mp hx).2 i h hu he⟩

end EPFForecast

section EPFReserve
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R : ℕ} {D E V : Finset ℕ}
    (P : epfScheme B m) (X : epfScout m) {x : epfG m}

lemma epfScheme.drop_norm (h : X.left ≤ t) (ht : t < m) (hn : t < N) :
    epfStable (2^N) (fun x => P.w X.left t x - P.w X.left (t+1) x)
      (Real.exp (1+P.η)) := by
  refine ((P.monitor.stable _ _ h ht.le N hn.le).sub
    (P.monitor.stable _ _ (by omega) ht N hn) (by positivity)).mono (by positivity) ?_
  rw [Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos P.η).le]

lemma epfScheme.test_norm (ha : a ≤ t) (hd : D ⊆ Ico a t)
    (ht : t ≤ m) (hn : t ≤ N) : epfStable (2^N) (P.test a t D)
    (Real.exp (P.η*(P.state a D t).positive.card + (1+P.η)*D.card + P.η)) := by
  let Q := fun (_ : ℕ) (D : Finset ℕ) (X : epfScout m) =>
    epfStable (2^N) X.coef (Real.exp (P.η*X.positive.card + (1+P.η)*D.card))
  have hh : Q t D (P.state a D t) := by
    apply P.fold ha hd
    · simpa [Q,epfScout.start] using epfStable.one ((2:ℝ)^N) (2^m)
    · intro s hs hs' D hd X hX ih
      by_cases hw : P.vote X s
      · have hp : s ∉ X.positive := fun h => (mem_Ico.mp (hX.slots h)).2.false
        simp only [Q,epfScheme.advance,if_pos hw,Bool.false_eq_true,if_false,
          card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
        exact ((show epfStable _ _ _ from ih).mul (P.monitor.stable _ _ hX.place
          (hs'.le.trans ht) N (hs'.le.trans hn)) (by positivity)).mono (by positivity)
            (by rw [← Real.exp_add,Real.exp_le_exp]; linarith)
      simpa only [epfScheme.advance,if_neg hw,Bool.false_eq_true,if_false] using ih
    intro s hs hs' D hd X hX ih
    by_cases hw : P.vote X s
    · simp only [Q,epfScheme.advance,if_pos hw,if_true]
      exact (epfStable.zero _ _).mono (by positivity) (Real.exp_pos _).le
    have hp : s ∉ D := fun h => (mem_Ico.mp (hd h)).2.false
    simp only [Q,epfScheme.advance,if_neg hw,if_true,card_insert_of_notMem hp,
      Nat.cast_add,Nat.cast_one]
    exact ((show epfStable _ _ _ from ih).mul (P.drop_norm X hX.place
      (hs'.trans_le ht) (hs'.trans_le hn)) (by positivity)).mono (by positivity)
        (by rw [← Real.exp_add,Real.exp_le_exp]; linarith)
  rw [Real.exp_add]
  exact (show epfStable _ _ _ from hh).mul
    (P.monitor.stable _ _ (P.substrate ha hd).place ht N hn) (by positivity)

end EPFReserve

section EPFAlive
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C : ℝ}

lemma epf_powerset_cost (V : Finset ℕ) (Q : Finset (Finset ℕ))
    (h : ∀ D ∈ Q, D ⊆ V ∧ L*D.card ≤ C) :
    (Q.card:ℝ) ≤ Real.exp (C+V.card*Real.exp (-L)) := by
  have hh : Q ⊆ V.powerset := fun _ h' => mem_powerset.mpr (h _ h').1
  have he (D) (hD : D ∈ Q) : Real.exp (-C) ≤ ∏ _i ∈ D, Real.exp (-L) := by
    rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
    linarith [(h D hD).2]
  have h₁ := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg hh
    (fun _ _ _ => prod_nonneg (fun _ _ => (Real.exp_pos _).le)))
  rw [sum_const,nsmul_eq_mul,← prod_one_add,prod_const] at h₁
  have h₂ : 1+Real.exp (-L) ≤ Real.exp (Real.exp (-L)) :=
    by linarith [Real.add_one_le_exp (Real.exp (-L))]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-C))
  rw [← Real.exp_add,show C+V.card*Real.exp (-L)+ -C = V.card*Real.exp (-L) by ring,
    Real.exp_nat_mul]
  exact h₁.trans (pow_le_pow_left₀ (by positivity) h₂ _)

structure epfFinance (P : epfScheme B m) (k : ℕ) (C δ : ℝ) : Prop where
  size : P.experts.card ≤ Real.exp (δ*k)
  allot : ∀ V ∈ P.experts, V.card ≤ C*k
  premium : P.penalty*C ≤ δ
  mass : 1 ≤ δ*k
  tuned : P.η ≤ δ ∧ P.η ≤ P.rate ∧ 1+P.η ≤ P.dropRate
  entropy : C*(P.R+1)*Real.exp (-P.dropRate) ≤ δ

noncomputable def epfScheme.list (P : epfScheme B m) (a t : ℕ) (L : ℝ) :=
  (Ico a t).powerset.filter fun D => Real.exp (-L) ≤ P.total (P.state a D t)

lemma epfFinance.penalties (h : epfFinance P k C δ) (ha : a ≤ t)
    (hd : D ∈ P.list a t (δ*k)) :
    P.rate*(P.state a D t).positive.card + P.dropRate*D.card ≤ 2*δ*k := by
  obtain ⟨hd,h₀⟩ := mem_filter.mp hd
  have hh := h₀.trans ((P.substrate ha (mem_powerset.mp hd)).value.trans
    (mul_le_mul_of_nonneg_right h.size (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp] at hh
  linarith

lemma epfFinance.retained (h : epfFinance P k C δ) (ha : a ≤ t)
    (hd : D ∈ P.list a t (δ*k)) :
    ∃ V ∈ P.experts, D ⊆ epfForward P.R V := by
  obtain ⟨hd,h₀⟩ := mem_filter.mp hd
  have hs := P.substrate ha (mem_powerset.mp hd)
  have hh := (Real.exp_pos _).trans_le h₀
  obtain ⟨V,hV,hv⟩ := exists_ne_zero_of_sum_ne_zero hh.ne'
  exact ⟨V,hV,hs.held V ((hs.nn V).lt_of_ne (Ne.symm hv))⟩

lemma epfFinance.list_card (h : epfFinance P k C δ) (ha : a ≤ t) :
    ((P.list a t (δ*k)).card:ℝ) ≤ Real.exp (4*δ*k) := by
  let Q := P.list a t (δ*k)
  have he (V) (hV : V ∈ P.experts) :
      ∑ D ∈ Q.filter (fun D => D ⊆ epfForward P.R V), (1:ℝ) ≤ Real.exp (3*δ*k) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine le_trans (epf_powerset_cost (epfForward P.R V) _ (L:=P.dropRate) (C:=2*δ*k) ?_) ?_
    · intro D hD
      obtain ⟨hh,h'⟩ := mem_filter.mp hD
      exact ⟨h',le_trans (le_add_of_nonneg_left (mul_nonneg P.rate_pos.le (Nat.cast_nonneg _)))
        (h.penalties ha hh)⟩
    rw [Real.exp_le_exp]
    have h₁ := (Nat.cast_le (α:=ℝ)).mpr (epf_forward_card P.R V)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (h.allot _ hV) (by positivity))
    linarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-P.dropRate)).le,
      mul_le_mul_of_nonneg_right h.entropy (Nat.cast_nonneg (α:=ℝ) k)]
  have hh := epf_clock_sum Q P.experts (fun D V => D ⊆ epfForward P.R V) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ hD => h.retained ha hD) (D:=Real.exp (3*δ*k)) (fun V hV => by
      refine le_trans ?_ (he _ hV)
      rw [sum_const,sum_const]
      exact le_of_eq (by congr 2; ext z; simp))
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right h.size (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end EPFAlive

section EPFResidual
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C : ℝ}

noncomputable def epfScheme.residual (P : epfScheme B m) (a t : ℕ) (L : ℝ) (x : epfG m) :=
  1 - ∑ D ∈ P.list a t L, P.test a t D x

lemma epfFinance.residual_zero (h : epfFinance P k C δ) (ha : a ≤ t) (ht : t ≤ m)
    (hV : V ∈ P.experts) (hv : epfSupport B a t (epfAngle x) ⊆ V) :
    P.residual a t (δ*k) x = 0 := by
  unfold epfScheme.residual
  rw [← P.sum ha ht x]
  apply sub_eq_zero.mpr
  symm
  apply sum_subset (filter_subset _ _)
  intro D hd hD
  by_contra hn
  have hh := P.expert ha (mem_powerset.mp hd) ht hv hn
  have hp := mul_le_mul_of_nonneg_left (h.allot _ hV) P.penalty_pos.le
  have h₀ : Real.exp (-(δ*k)) ≤ Real.exp (-P.penalty*V.card) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h.premium (Nat.cast_nonneg (α:=ℝ) k)]
  apply hD
  exact mem_filter.mpr ⟨hd,h₀.trans (hh.trans (single_le_sum
    (f:=(P.state a D t).weight) (fun W _ => (P.substrate ha (mem_powerset.mp hd)).nn W) hV))⟩

lemma epfFinance.mask_bound (h : epfFinance P k C δ) (ha : a ≤ t) (ht : t ≤ m)
    (hn : t ≤ N) (hd : D ∈ P.list a t (δ*k)) :
    epfStable (2^N) (P.test a t D) (Real.exp (3*δ*k)) := by
  refine (P.test_norm ha (mem_powerset.mp (mem_filter.mp hd).1) ht hn).mono (by positivity) ?_
  rw [Real.exp_le_exp]
  obtain ⟨h₁,h₂,h₃⟩ := h.tuned
  have hp : (0:ℝ) < k := pos_of_mul_pos_right (one_pos.trans_le h.mass)
    (P.monitor.cost.trans h₁)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.cast_pos.mp hp
  linarith [h.penalties ha hd,
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (P.state a D t).positive.card),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) D.card),
    mul_le_mul_of_nonneg_left hk (P.monitor.cost.trans h₁)]

lemma epfFinance.residual_bound (h : epfFinance P k C δ) (ha : a ≤ t) (ht : t ≤ m)
    (hn : t ≤ N) :
    epfStable (2^N) (P.residual a t (δ*k)) (Real.exp (8*δ*k)) := by
  have hh := epfStable.sum (P.list a t (δ*k)) (P.test a t)
    (fun _ => Real.exp (3*δ*k)) (by positivity : 0 < (2:ℝ)^N) (fun _ hd => h.mask_bound ha ht hn hd)
  refine ((epfStable.one _ _).sub hh (by positivity)).mono (by positivity) ?_
  rw [sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_right (h.list_card ha) (Real.exp_pos (3*δ*k)).le
  have hp := h.mass
  have h₂ : 1 ≤ Real.exp (7*δ*k) := Real.one_le_exp_iff.mpr (by linarith)
  have h₃ : 2 ≤ Real.exp (δ*k) := by linarith [Real.add_one_le_exp (δ*k)]
  rw [← Real.exp_add,show 4*δ*k+3*δ*k = 7*δ*k by ring] at h₁
  rw [show 8*δ*k = 7*δ*k+δ*k by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (7*δ*k)).le]

noncomputable def epfScheme.amplifier (P : epfScheme B m) (δ : ℝ) :=
  (2*δ/P.rate+2*δ/P.dropRate+1)*(P.R+1)

lemma epfFinance.board_bound (h : epfFinance P k C δ) (ha : a ≤ t)
    (hd : D ∈ P.list a t (δ*k)) :
    ((P.board a t D).card:ℝ) ≤ P.amplifier δ*k := by
  let X := P.state a D t
  have hh : P.rate*X.positive.card + P.dropRate*D.card ≤ 2*δ*k := h.penalties ha hd
  have hp : (0:ℝ) < k := pos_of_mul_pos_right (one_pos.trans_le h.mass)
    (P.monitor.cost.trans h.tuned.1)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.cast_pos.mp hp
  have h₁ : (X.positive.card:ℝ) ≤ 2*δ/P.rate*k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ P.rate_pos]
    linarith [mul_nonneg P.drop_pos.le (Nat.cast_nonneg (α:=ℝ) D.card)]
  have h₂ : (D.card:ℝ) ≤ 2*δ/P.dropRate*k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ P.drop_pos]
    linarith [mul_nonneg P.rate_pos.le (Nat.cast_nonneg (α:=ℝ) X.positive.card)]
  have h₃ : (X.positive.card:ℝ)+D.card+1 ≤ (2*δ/P.rate+2*δ/P.dropRate+1)*k := by linarith
  refine (Nat.cast_le.mpr (P.board_card a t D)).trans ?_
  push_cast
  rw [epfScheme.amplifier,mul_right_comm _ ((P.R:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right h₃ (by positivity)

end EPFResidual

section EPFPlan
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k J H : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C : ℝ}

noncomputable def epfAlarmFee (B : Finset ℕ) (H J : ℕ) :=
  B.card*(5*((1:ℝ)/2^(H-J)))

structure epfPlan (B : Finset ℕ) (C δ : ℝ) where
  J : ℕ
  H : ℕ
  basis : epfBounded B J
  large : J ≤ H
  penalty : ℝ
  penalty_pos : 0 < penalty
  threshold : ℝ
  threshold_pos : 0 < threshold
  dropRate : ℝ
  drop_pos : 0 < dropRate
  drop : (((3*H+12:ℕ):ℝ)+1)*threshold ≤ Real.exp (-dropRate)
  premium : penalty*C ≤ δ
  tuned : epfAlarmFee B H J ≤ δ ∧
    epfAlarmFee B H J ≤ threshold*(1-Real.exp (-penalty)) ∧
    1+epfAlarmFee B H J ≤ dropRate
  entropy : C*(((3*H+12:ℕ):ℝ)+1)*Real.exp (-dropRate) ≤ δ

lemma epf_alarm_thresh (B : Finset ℕ) (J : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, epfAlarmFee B (J+8*n) J ≤ Real.exp (-2*n)*δ := by
  filter_upwards [epf_dom_pow 0 (B.card*5/δ) (by norm_num : (1:ℝ) < 2)] with n he
  rw [pow_zero,mul_one,div_le_iff₀ hd] at he
  have hh : Real.exp (2*n) ≤ (2:ℝ)^(4*n) := by
    rw [mul_comm (4:ℕ),pow_mul,← Real.log_le_log_iff (Real.exp_pos _) (by positivity),
      Real.log_exp,Real.log_pow,Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have h₀ := mul_le_mul he hh (Real.exp_pos _).le (by positivity)
  have h₁ : (2:ℝ)^n*2^(4*n) ≤ 2^(8*n) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [epfAlarmFee,Nat.add_sub_cancel_left,neg_mul,Real.exp_neg,inv_mul_eq_div]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₁ hd.le]

lemma epf_radius_thresh (J : ℕ) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C*(((3*(J+8*n)+12:ℕ):ℝ)+1)*Real.exp (-(n:ℝ)) ≤ δ := by
  let A := (3*J+37:ℝ)
  filter_upwards [epf_dom_pow 1 (C*A/δ) (by rw [Real.one_lt_exp_iff]; norm_num :
    (1:ℝ) < Real.exp 1)] with n he
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hd,← Real.exp_nat_mul,mul_one] at he
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm δ]
  push_cast
  have h : 3*((J:ℝ)+8*n)+12+1 ≤ A*(n+1) := by dsimp [A]; nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left h hc.le) (by rwa [← mul_assoc])

lemma epf_plan {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hc : 1 ≤ C) (hd : 0 < δ) : Nonempty (epfPlan B C δ) := by
  obtain ⟨J,hJ⟩ := hb.bounded
  have hc' := one_pos.trans_le hc
  let L := δ/C
  have hp : 0 < L := by unfold L; positivity
  have h₀ : 0 < 1-Real.exp (-L) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩ := ((epf_alarm_thresh B J hd).and
    ((epf_alarm_thresh B J h₀).and ((epf_radius_thresh J hc' hd).and
      ((epf_radius_thresh J one_pos one_pos).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1+δ))))))).exists
  have ht : Real.exp (-2*n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have h₆ := h₁.trans (mul_le_of_le_one_left hd.le ht)
  refine ⟨{ J := J
            H := J+8*n
            basis := hJ
            large := by omega
            penalty := L
            penalty_pos := hp
            threshold := Real.exp (-2*n)
            threshold_pos := Real.exp_pos _
            dropRate := n
            drop_pos := by linarith
            drop := ?_
            premium := by dsimp [L]; rw [div_mul_cancel₀ _ hc'.ne']
            tuned := ⟨h₆,h₂,by linarith⟩
            entropy := h₃ }⟩
  rw [one_mul] at h₄
  rw [show (-2:ℝ)*n = -(n:ℝ)+ -n by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h₄

noncomputable def epfPlan.scheme (p : epfPlan B C δ) (m : ℕ) (Q : Finset (Finset ℕ)) :
    epfScheme B m where
  experts := Q
  R := 3*p.H+12
  η := epfAlarmFee B p.H p.J
  w := epfAlarm B m p.H
  monitor := epf_alarm p.basis p.large m
  penalty := p.penalty
  penalty_pos := p.penalty_pos
  threshold := p.threshold
  threshold_pos := p.threshold_pos
  dropRate := p.dropRate
  drop_pos := p.drop_pos
  drop := p.drop

noncomputable def epfPlan.amplifier (p : epfPlan B C δ) :=
  (p.scheme 0 ∅).amplifier δ

lemma epfPlan.finance (p : epfPlan B C δ) (m : ℕ) {Q : Finset (Finset ℕ)}
    (hs : Q.card ≤ Real.exp (δ*k)) (ha : ∀ V ∈ Q, V.card ≤ C*k) (hk : 1 ≤ δ*k) :
    epfFinance (p.scheme m Q) k C δ :=
  ⟨hs,ha,p.premium,hk,p.tuned,p.entropy⟩

end EPFPlan

section EPFTicket
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k K : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C A ε : ℝ}

abbrev epfTicket := ℕ × Finset ℕ

structure epfSeries (B : Finset ℕ) (m a t K : ℕ) (A δ : ℝ) where
  book : Finset epfTicket
  U : epfTicket → Finset ℕ
  F : epfTicket → epfG m → ℂ
  lower : ∀ i ∈ book, K ≤ i.1
  number : ∀ k, ((book.filter fun i => i.1 = k).card:ℝ) ≤ Real.exp (4*δ*k)
  area : ∀ i ∈ book, U i ⊆ Ico a t ∧ (U i).card ≤ A*(i.1:ℝ)
  sum : ∀ x, ∑ i ∈ book, F i x = 1
  cost : ∀ i ∈ book, ∀ N ≥ t, epfStable (2^N) (F i) (Real.exp (16*δ*i.1-8*δ*K))
  cover : ∀ i ∈ book, ∀ x, F i x ≠ 0 → epfSupport B a t (epfAngle x) ⊆ U i
  price : ∀ i ∈ book, ∀ x, F i x ≠ 0 → |epfAngle x| * 2^a ≤ 1 →
    i.1 ≤ max K (2*(epfSupport B a t (epfAngle x)).card)

lemma epf_series_last (B : Finset ℕ) (m : ℕ) (h : t-a ≤ K)
    (ha : 1 ≤ A) (hd : 0 < δ) : Nonempty (epfSeries B m a t K A δ) := by
  refine ⟨{ book := {(K,∅)}, U := fun _ => Ico a t, F := fun _ _ => 1,
            lower := ?_, number := ?_, area := ?_, sum := ?_, cost := ?_,
            cover := ?_, price := ?_ }⟩
  · simp
  · intro k
    refine le_trans ?_ (Real.one_le_exp_iff.mpr (by positivity))
    exact_mod_cast (card_filter_le _ _).trans (card_singleton _).le
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨Subset.refl _,?_⟩
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr h).trans (le_mul_of_one_le_left (by positivity) ha)
  · simp
  · intro i hi N hn
    obtain rfl := mem_singleton.mp hi
    refine (epfStable.one _ _).mono (by positivity) (Real.one_le_exp_iff.mpr ?_)
    dsimp
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) K)]
  · exact fun _ _ _ _ => filter_subset _ _
  · intro i hi x _ _
    obtain rfl := mem_singleton.mp hi
    dsimp
    omega

noncomputable def epfScheme.layer (P : epfScheme B m) (a t K : ℕ) (δ : ℝ) :=
  (P.list a t (δ*K)).image (fun D => (K,D))

lemma epf_layer_mem {j : epfTicket} :
    j ∈ P.layer a t K δ ↔ j.1 = K ∧ j.2 ∈ P.list a t (δ*K) := by
  rcases j with ⟨i,D⟩
  simp [epfScheme.layer,eq_comm,and_comm]

lemma epfSeries.later (q : epfSeries B m a t (2*K) A δ)
    (hk : 0 < K) {j : epfTicket} (hj : j ∈ q.book) : K < j.1 := by
  have hh := q.lower j hj
  omega

lemma epfSeries.fresh (q : epfSeries B m a t (2*K) A δ)
    (hk : 0 < K) (P : epfScheme B m) : Disjoint (P.layer a t K δ) q.book :=
  disjoint_left.mpr fun _ h h' => (q.later hk h').ne' (epf_layer_mem.mp h).1

lemma epfFinance.join_number (h : epfFinance P K C δ) (ha : a ≤ t) (hk : 0 < K)
    (q : epfSeries B m a t (2*K) A δ) (k : ℕ) :
    (((P.layer a t K δ ∪ q.book).filter fun j => j.1=k).card:ℝ) ≤ Real.exp (4*δ*k) := by
  by_cases h' : k = K
  · subst k
    refine le_trans ?_ (h.list_card ha)
    apply Nat.cast_le.mpr
    refine (card_le_card ?_).trans (card_image_le (s:=P.list a t (δ*K))
      (f:=fun D => (K,D)))
    intro j hj
    obtain ⟨hh,hj'⟩ := mem_filter.mp hj
    exact (mem_union.mp hh).resolve_right (fun h => (q.later hk h).ne' hj')
  refine le_trans ?_ (q.number k)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hh,hj'⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(mem_union.mp hh).resolve_left (fun h => h'
    (hj'.symm.trans (epf_layer_mem.mp h).1)),hj'⟩

end EPFTicket

section EPFJoin
open Finset
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k K : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C A ε : ℝ}

noncomputable def epfSeries.joinF (q : epfSeries B m a t (2*K) A δ) (P : epfScheme B m)
    (j : epfTicket) (x : epfG m) :=
  if j.1 = K then P.test a t j.2 x else P.residual a t (δ*K) x * q.F j x

noncomputable def epfSeries.joinU (q : epfSeries B m a t (2*K) A δ) (P : epfScheme B m)
    (j : epfTicket) :=
  if j.1 = K then P.board a t j.2 else q.U j

lemma epfSeries.join_sum (q : epfSeries B m a t (2*K) A δ) (P : epfScheme B m)
    (hk : 0 < K) (x : epfG m) :
    ∑ j ∈ P.layer a t K δ ∪ q.book, q.joinF P j x = 1 := by
  rw [sum_union (q.fresh hk P),epfScheme.layer,sum_image (by
    intro i _ j _ he
    exact (Prod.mk.inj he).2)]
  have he : ∑ j ∈ q.book, q.joinF P j x = P.residual a t (δ*K) x := by
    conv_rhs => rw [← mul_one (P.residual a t (δ*K) x),← q.sum x,mul_sum]
    exact sum_congr rfl fun j hj => if_neg (q.later hk hj).ne'
  rw [he]
  simp [epfSeries.joinF,epfScheme.residual]

lemma epfFinance.join_cost (h : epfFinance P K C δ) (ha : a ≤ t) (hk : 0 < K)
    (ht : t ≤ m) (q : epfSeries B m a t (2*K) A δ) (j : epfTicket)
    (hj : j ∈ P.layer a t K δ ∪ q.book) (N : ℕ) (hn : t ≤ N) :
    epfStable (2^N) (q.joinF P j) (Real.exp (16*δ*j.1-8*δ*K)) := by
  rcases mem_union.mp hj with hd|hd
  · obtain ⟨hh,hj⟩ := epf_layer_mem.mp hd
    unfold epfSeries.joinF
    simp only [epfSeries.joinF,hh,if_true]
    exact (h.mask_bound ha ht hn hj).mono (by positivity)
      (Real.exp_le_exp.mpr (by linarith [h.mass]))
  unfold epfSeries.joinF
  simp only [epfSeries.joinF,if_neg (q.later hk hd).ne']
  refine ((h.residual_bound ha ht hn).mul (q.cost _ hd N hn)
    (by positivity)).mono (by positivity) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

lemma epfFinance.join (h : epfFinance P K C δ) (ha : a ≤ t) (hk : 0 < K)
    (ht : t ≤ m) (q : epfSeries B m a t (2*K) A δ) (hA : P.amplifier δ ≤ A)
    (hh : ∀ x : ℝ, |x| * 2^a ≤ 1 → (epfSupport B a t x).card ≤ K →
      ∃ V ∈ P.experts, epfSupport B a t x ⊆ V) :
    Nonempty (epfSeries B m a t K A δ) := by
  refine ⟨{ book := P.layer a t K δ ∪ q.book
            U := q.joinU P
            F := q.joinF P
            lower := ?_
            number := h.join_number ha hk q
            area := ?_
            sum := q.join_sum P hk
            cost := h.join_cost ha hk ht q
            cover := ?_
            price := ?_ }⟩
  · intro j hj
    rcases mem_union.mp hj with h|h
    · exact (epf_layer_mem.mp h).1.ge
    exact (q.later hk h).le
  · intro j hj
    rcases mem_union.mp hj with h'|h'
    · obtain ⟨he,hj'⟩ := epf_layer_mem.mp h'
      simp only [epfSeries.joinU,he,if_true]
      exact ⟨P.board_sub _ _ _,(h.board_bound ha hj').trans
        (mul_le_mul_of_nonneg_right hA (by positivity))⟩
    simp only [epfSeries.joinU,if_neg (q.later hk h').ne']
    exact q.area _ h'
  · intro j hj x hx
    rcases mem_union.mp hj with h'|h'
    · obtain ⟨he,hj'⟩ := epf_layer_mem.mp h'
      simp only [epfSeries.joinU,epfSeries.joinF,he,if_true] at hx ⊢
      exact P.board_support ha (mem_powerset.mp (mem_filter.mp hj').1) ht hx
    simp only [epfSeries.joinU,epfSeries.joinF,if_neg (q.later hk h').ne'] at hx ⊢
    exact q.cover _ h' _ (mul_ne_zero_iff.mp hx).2
  intro j hj x hx h'
  rcases mem_union.mp hj with hd|hd
  · rw [(epf_layer_mem.mp hd).1]
    omega
  simp only [epfSeries.joinF,if_neg (q.later hk hd).ne'] at hx
  obtain ⟨hn,hq⟩ := mul_ne_zero_iff.mp hx
  have hp := q.price j hd _ hq h'
  have hu : K < (epfSupport B a t (epfAngle x)).card := by
    by_contra! hK
    obtain ⟨V,hV,hv⟩ := hh _ h' hK
    exact hn (h.residual_zero ha ht hV hv)
  omega

end EPFJoin

section EPFSeries
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {a s t u v i m N R k K : ℕ} {D E V : Finset ℕ}
    {P : epfScheme B m} {X : epfScout m} {x : epfG m} {δ L C A ε : ℝ}

lemma epf_series_exists {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hc : epfClockCover B) (hd : 0 < δ) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ ∀ a t m K : ℕ, a ≤ t → t ≤ m →
      C*epfLL (t-a) ≤ K → Nonempty (epfSeries B m a t K A δ) := by
  obtain ⟨C,hC,hh⟩ := hc δ 1 hd le_rfl
  obtain ⟨plan⟩ := epf_plan hb hC hd
  let L := max C (1/δ)
  let A := max 1 plan.amplifier
  refine ⟨L,A,hC.trans (le_max_left _ _),le_max_left _ _,?_⟩
  intro a t m K ha ht hk
  induction n : t-a-K using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    rcases le_or_gt (t-a) K with hs|hs
    · exact epf_series_last _ _ hs (le_max_left _ _) hd
    have hl := epf_ll_one (t-a)
    have h₁ := (mul_le_mul_of_nonneg_right (show C ≤ L from le_max_left _ _)
      (zero_le_one.trans hl)).trans hk
    have h₂ : 1/δ ≤ K := (le_max_right C _).trans ((le_mul_of_one_le_right
      (zero_le_one.trans (hC.trans (le_max_left C _))) hl).trans hk)
    rw [div_le_iff₀ hd,mul_comm (K:ℝ)] at h₂
    have hK : 0 < K := Nat.cast_pos.mp (pos_of_mul_pos_right (one_pos.trans_le h₂) hd.le)
    obtain ⟨Q,hq,hq',hu⟩ := hh a t K ha h₁
    have hf := plan.finance m hq (fun V hV => (hq' _ hV).2) h₂
    have h₃ : L*epfLL (t-a) ≤ (↑(2*K:ℕ):ℝ) :=
      hk.trans (Nat.cast_le.mpr (by omega))
    obtain ⟨q⟩ := ih (t-a-2*K) (by omega) (2*K) h₃ rfl
    exact hf.join ha hK ht q (le_max_right _ _) hu

lemma epfSeries.kraft (q : epfSeries B m a t K A δ) (hd : 0 < δ) :
    ∑ j ∈ q.book, Real.exp (-(5*δ*j.1)) ≤ 1/(1-Real.exp (-δ)) := by
  let L := q.book.sup Prod.fst + 1
  have hf : Set.MapsTo Prod.fst (q.book:Set epfTicket) (Ico 0 L:Finset ℕ) :=
    fun j hj => mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hj)⟩
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (b:=∑ k ∈ Ico 0 L, Real.exp (-δ*k)) ?_ ?_
  · apply sum_le_sum
    intro k _
    refine le_trans (b:=∑ _j ∈ q.book.filter (fun j => j.1=k), Real.exp (-(5*δ*k))) ?_ ?_
    · apply sum_le_sum
      intro j hj
      rw [(mem_filter.mp hj).2]
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (q.number k) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  simpa using epf_exp_tail hd 0 L

end EPFSeries
section EPFStory
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a K n m r j : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ : ℝ} {Ω : Type} [Fintype Ω]

noncomputable def epfJointMask
    (q : ∀ i, epfSeries B m a (v i) K C δ) (y : ℕ → epfTicket)
    (j : ℕ) (x : epfG m) : ℂ :=
  ∏ i : Fin j, (q i).F (y i) x

structure epfStory (Ω : Type) [Fintype Ω] (B : Finset ℕ) (a K n m r : ℕ)
    (v : ℕ → ℕ) (F : epfG m → ℂ) (D C δ : ℝ) where
  q : ∀ i, epfSeries B m a (v i) K C δ
  p : epLaw Ω
  x : Ω → epfG m
  y : Ω → ℕ → epfTicket
  mass : p.mass = 1
  live : ∀ ω, 0 < p.w ω → F (x ω) ≠ 0
  choice : ∀ ω, 0 < p.w ω → ∀ i ≤ n, y ω i ∈ (q i).book ∧ (q i).F (y ω i) (x ω) ≠ 0
  bound : ∀ j < n, ∀ ω, 0 < p.w ω → ∀ J : Set (epfG m),
     D * p.E (fun z => if (∀ i ≤ j+1, y z i = y ω i) ∧ x z ∈ J then 1 else 0)
     ≤ epfBill 1 r (m-v j) (fun t => F t * epfJointMask q (y ω) (j+2) t) J

lemma epf_ll_mono : Monotone epfLL := by
  intro u v h
  apply add_le_add_right
  exact Real.log_le_log (Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) u]))
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 4))

lemma epf_story_choices {h : Finset epfTicket}
    (q : epfSeries B m a j K C δ) (hsub : q.book ⊆ h) (t : epfG m) :
    ∑ y : h, (if (y:epfTicket) ∈ q.book then q.F y t else 0) = 1 := by
  refine (sum_attach h (fun y => if y ∈ q.book then q.F y t else 0)).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  exact q.sum t

end EPFStory

section EPFSerial
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a K n m r j : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ : ℝ} {Ω : Type} [Fintype Ω]

lemma epf_story_of (q : ∀ i, epfSeries B m a (v i) K C δ)
    (r n : ℕ) (hv : Monotone v) (hd : 0 < D) (hf : D ≤ ‖∑ x, F x‖) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, Nonempty (epfStory Ω B a K n m r v F D C δ) := by
  let L := (range (n+1)).biUnion fun i => (q i).book
  let Y := ↥L
  let P : ℕ → Y → epfG m → ℂ := fun i y t =>
    if (y:epfTicket) ∈ (q i).book then (q i).F y t else 0
  have hp : ∀ i < n+1, ∀ t, ∑ y, P i y t = 1 := fun i hi t =>
    epf_story_choices (q i) (fun _ hz => mem_biUnion.mpr ⟨i,mem_range.mpr hi,hz⟩) t
  let V i := m-v (i-2)
  have hV : ∀ i < n+1, V (i+1) ≤ V i :=
    fun i _ => Nat.sub_le_sub_left (hv (by omega : i-2 ≤ i+1-2)) m
  obtain ⟨p,x,hm,hl,hh⟩ := epf_packet 1 r V hV F P hp hd hf
  let Ω := (Fin (n+1) → Y) × epfG m
  let y (ω : Ω) (i : ℕ) := if h : i < n+1 then (ω.1 ⟨i,h⟩ : epfTicket) else (0,∅)
  have hc : ∀ ω, 0 < p.w ω → ∀ i ≤ n, y ω i ∈ (q i).book ∧ (q i).F (y ω i) (x ω) ≠ 0 := by
    intro ω hω i hi
    have hi' : i < n+1 := by omega
    have he := (hl ω hω).2 ⟨i,hi'⟩
    simp only [y,dif_pos hi',P] at he ⊢
    split at he
    · exact ⟨by assumption,he⟩
    · exact (he rfl).elim
  refine ⟨Ω,inferInstance,⟨⟨q,p,x,y,hm,fun ω hω => (hl _ hω).1,hc,?_⟩⟩⟩
  intro j hj ω hω J
  have hj' : j+2 ≤ n+1 := by omega
  have he := hh (j+2) hj' (epfCut _ _ hj' ω.1) J
  have hF : epfAmp F P (j+2) (epfCut _ _ hj' ω.1) =
      fun t => F t * epfJointMask q (y ω) (j+2) t := by
    funext t
    apply congrArg (F t * ·)
    apply prod_congr rfl
    intro i hi
    have h := (hc ω hω i (by omega)).1
    have hi' : (i:ℕ) < n+1 := by omega
    simp only [y,dif_pos hi',epfCut,P] at h ⊢
    exact if_pos h
  have hV' : V (j+2) = m-v j := by simp [V]
  rw [hF,hV'] at he
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply p.E_mono
  intro z _
  split
  next h =>
    have he' : epfCut _ _ hj' z.1 = epfCut _ _ hj' ω.1 := by
      funext i
      have hh := h.1 i (by omega)
      have hi' : (i:ℕ) < n+1 := by omega
      simp only [y,dif_pos hi'] at hh
      exact Subtype.ext hh
    rw [if_pos ⟨he',h.2⟩]
  next => split <;> norm_num

end EPFSerial

section EPFExpense
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {a K n m r j : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ : ℝ} {Ω : Type} [Fintype Ω]

variable (s : epfStory Ω B a K n m r v F D C δ)

noncomputable def epfStory.k (ω : Ω) (i : ℕ) : ℝ := (s.y ω i).1
noncomputable def epfStory.clock (ω : Ω) (i : ℕ) := (s.q i).U (s.y ω i)
noncomputable def epfStory.pay (ω : Ω) (j : ℕ) :=
  ∑ i ∈ range j, 16*δ*s.k ω i

lemma epfStory.small {ω : Ω} (hω : 0 < s.p.w ω) (hj : j ≤ n)
    (hx : |epfAngle (s.x ω)| * 2^a ≤ 1) :
    K ≤ s.k ω j ∧ s.k ω j ≤
      K + 2*((epfSupport B a (v j) (epfAngle (s.x ω))).card:ℝ) ∧
    epfSupport B a (v j) (epfAngle (s.x ω)) ⊆ s.clock ω j ∧
    s.clock ω j ⊆ Ico a (v j) ∧ ((s.clock ω j).card:ℝ) ≤ C*s.k ω j := by
  obtain ⟨hl,hm⟩ := s.choice _ hω j hj
  refine ⟨Nat.cast_le.mpr ((s.q j).lower _ hl),?_,(s.q j).cover _ hl _ hm,(s.q j).area _ hl⟩
  have h := (s.q j).price _ hl _ hm hx
  unfold epfStory.k
  exact_mod_cast (show (s.y ω j).1 ≤ K + 2*(epfSupport B a (v j)
    (epfAngle (s.x ω))).card by omega)

lemma epfStory.entropy (hj : j ≤ n) (hd : 0 < δ) :
    s.p.H (fun ω => s.y ω j) ≤
      Real.log (1/(1-Real.exp (-δ))) + s.p.E (fun ω => 5*δ*s.k ω j) := by
  let Q : epfTicket → ℝ := fun e => Real.exp (-(5*δ*e.1))
  have hs : s.p.vals (fun ω => s.y ω j) ⊆ (s.q j).book := by
    intro e he
    obtain ⟨ω,hω,rfl⟩ := s.p.mem_vals.mp he
    exact (s.choice _ hω j hj).1
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  refine (s.p.H_le_cost _ Q (div_pos one_pos he) (fun _ _ => Real.exp_pos _)
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Real.exp_pos _).le)).trans
      ((s.q j).kraft hd))).trans ?_
  simp only [Q,Real.log_exp,sub_neg_eq_add,epLaw.E_add,epLaw.E_const,s.mass,one_mul]
  exact le_rfl

lemma epfStory.stable {ω : Ω} (hω : 0 < s.p.w ω) (hj : j < n)
    (hv : Monotone v) (hd : 0 < δ) :
    epfStable (2^(v (j+1))) (epfJointMask s.q (s.y ω) (j+2))
      (Real.exp (s.pay ω (j+2))) := by
  unfold epfStory.pay epfJointMask
  rw [← Fin.sum_univ_eq_sum_range,Real.exp_sum]
  apply epfStable.prod _ _ _ (by positivity)
  intro i _
  have hm := (s.choice ω hω i (by omega)).1
  apply ((s.q i).cost _ hm _ (hv (by omega))).mono (by positivity)
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

end EPFExpense
section EPFImage
open Finset AddChar ZMod
open scoped Classical

variable {α β γ G : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype G]
    [AddCommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]

noncomputable def epLaw.ce (p : epLaw α) (F : α → ℂ) : ℂ :=
  ∑ x, (p.w x:ℂ)*F x

noncomputable def epLaw.push (p : epLaw α) (f : α → β) : epLaw β :=
  ⟨p.atom f,fun _ => p.atom_nn _ _⟩

noncomputable def epLaw.tuple (p : ∀ i, epLaw (X i)) : epLaw (∀ i, X i) :=
  ⟨fun x => ∏ i, (p i).w (x i),fun x => prod_nonneg fun i _ => (p i).nn _⟩

lemma epLaw.ce_ofReal (p : epLaw α) (f : α → ℝ) :
    p.ce (fun x => f x) = p.E f := by simp [E,ce]

lemma epLaw.ce_le (p : epLaw α) (f : α → ℂ) :
    ‖p.ce f‖ ≤ p.E (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nn _),E]
  exact le_rfl

lemma epLaw.ce_sum (p : epLaw α) (s : Finset β) (f : β → α → ℂ) :
    p.ce (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.ce (f i) := by
  unfold ce
  simp_rw [mul_sum]
  exact sum_comm

lemma epLaw.ce_comm (p : epLaw α) (q : epLaw β) (f : α → β → ℂ) :
    p.ce (fun x => q.ce (f x)) = q.ce (fun y => p.ce (fun x => f x y)) := by
  unfold ce
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma epLaw.ce_mul (p : epLaw α) (f : α → ℂ) (c : ℂ) :
    p.ce (fun x => f x * c) = p.ce f * c := by simp only [ce,sum_mul,mul_assoc]

lemma epLaw.mul_ce (p : epLaw α) (c : ℂ) (f : α → ℂ) :
    p.ce (fun x => c * f x) = c * p.ce f := by
  simp only [ce,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma epLaw.ce_const (p : epLaw α) (c : ℂ) :
    p.ce (fun _ => c) = p.mass * c := by simp [ce,mass,sum_mul]

lemma epLaw.ce_congr (p : epLaw α) {f g : α → ℂ}
    (h : ∀ x, 0 < p.w x → f x = g x) : p.ce f = p.ce g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with he|hx
  · rw [← he,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [h _ hx]

lemma epLaw.push_E (p : epLaw α) (f : α → β) (g : β → ℝ) :
    (p.push f).E g = p.E (fun x => g (f x)) := by
  simp only [E,push,atom,mass,slice,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

lemma epLaw.push_ce (p : epLaw α) (f : α → β) (g : β → ℂ) :
    (p.push f).ce g = p.ce (fun x => g (f x)) := by
  simp only [ce,push,atom,mass,slice,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul,apply_ite]

lemma epLaw.push_mass (p : epLaw α) (f : α → β) :
    (p.push f).mass = p.mass := by
  simpa only [E_const,mul_one] using p.push_E f (fun _ => 1)

lemma epLaw.push_pos (p : epLaw α) (f : α → β) (y : β) :
    0 < (p.push f).w y ↔ ∃ x, 0 < p.w x ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨x,((p.slice_pos f y x).mp (lt_of_le_of_ne ((p.slice f y).nn x) (Ne.symm hx))).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact p.atom_pos _ hx

end EPFImage

section EPFTuples
open Finset AddChar ZMod
open scoped Classical

variable {α β γ G : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype G]
    [AddCommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
lemma epLaw.ext_E {p q : epLaw α} (h : ∀ f, p.E f = q.E f) : p = q := by
  apply epLaw.ext
  funext z
  simpa [epLaw.E] using h (fun x => if x = z then 1 else 0)

lemma epLaw.mix_ce (p q : epLaw G) (f : G → ℂ) :
    (p.mix q).ce f = p.ce fun x => q.ce fun y => f (x+y) := by
  simp only [ce,mix,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  simp

lemma epLaw.push_mix {H : Type} [Fintype H] [AddCommGroup H] (p q : epLaw G) (f : G → H)
    (hf : ∀ x y, f (x+y) = f x + f y) :
    (p.mix q).push f = (p.push f).mix (q.push f) := by
  apply epLaw.ext_E
  intro g
  simp only [mix_E,push_E,hf]

lemma epLaw.push_push (p : epLaw α) (f : α → β) (g : β → γ) :
    (p.push f).push g = p.push fun x => g (f x) := by
  apply epLaw.ext_E
  intro h
  simp only [push_E]

lemma epLaw.tuple_E (p : ∀ i, epLaw (X i)) (f : ∀ i, X i → ℝ) :
    (epLaw.tuple p).E (fun x => ∏ i, f i (x i)) = ∏ i, (p i).E (f i) := by
  simp only [E,tuple,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (p i).w a * f i a)).symm

lemma epLaw.tuple_ce (p : ∀ i, epLaw (X i)) (f : ∀ i, X i → ℂ) :
    (epLaw.tuple p).ce (fun x => ∏ i, f i (x i)) = ∏ i, (p i).ce (f i) := by
  simp only [ce,tuple,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => ((p i).w a:ℂ) * f i a)).symm

lemma epLaw.tuple_mass (p : ∀ i, epLaw (X i)) :
    (epLaw.tuple p).mass = ∏ i, (p i).mass := by
  simpa only [prod_const_one,E_const,mul_one] using tuple_E p fun _ _ => 1

lemma epLaw.tuple_pos (p : ∀ i, epLaw (X i)) (x : ∀ i, X i) :
    0 < (epLaw.tuple p).w x ↔ ∀ i, 0 < (p i).w (x i) := by
  constructor
  · intro h i
    exact lt_of_le_of_ne ((p i).nn _) (Ne.symm (prod_ne_zero_iff.mp h.ne' i (mem_univ i)))
  exact fun h => Finset.prod_pos fun i _ => h i

lemma epLaw.tuple_mix (p q : ι → epLaw G) :
    epLaw.tuple (fun i => (p i).mix (q i)) = (epLaw.tuple p).mix (epLaw.tuple q) := by
  apply epLaw.ext
  funext z
  simp only [tuple,mix,Pi.sub_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i x => (p i).w x * (q i).w (z i-x))

lemma epLaw.tuple_push {Y : ι → Type} [∀ i, Fintype (Y i)]
    (p : ∀ i, epLaw (X i)) (f : ∀ i, X i → Y i) :
    epLaw.tuple (fun i => (p i).push (f i)) =
      (epLaw.tuple p).push (fun x i => f i (x i)) := by
  apply epLaw.ext
  funext z
  simp only [tuple,push,atom,slice,mass]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  split
  next h =>
    simp [show ∀ i, f i (x i) = z i from congrFun h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

end EPFTuples

section EPFVChar
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

abbrev epfVec (ι : Type) (M : ℕ) := ι → ZMod M

noncomputable def epfWave (x t : epfVec ι M) : ℂ :=
  ∏ i, stdAddChar (x i * t i)

noncomputable def epLaw.vhat (p : epLaw (epfVec ι M)) (t : epfVec ι M) : ℂ :=
  p.ce (fun x => epfWave x t)

lemma epf_wave_norm (x t : epfVec ι M) : ‖epfWave x t‖ = 1 := by
  simp [epfWave,norm_prod,epf_char_norm]

lemma epf_wave_comm (x t : epfVec ι M) : epfWave x t = epfWave t x := by
  unfold epfWave
  simp only [mul_comm]

lemma epf_wave_add (x y t : epfVec ι M) :
    epfWave (x+y) t = epfWave x t * epfWave y t := by
  simp only [epfWave,Pi.add_apply,add_mul,map_add_eq_mul,prod_mul_distrib]

lemma epf_wave_add_right (x y t : epfVec ι M) :
    epfWave t (x+y) = epfWave t x * epfWave t y := by
  rw [epf_wave_comm,epf_wave_add,epf_wave_comm x,epf_wave_comm y]

lemma epLaw.vhat_mix (p q : epLaw (epfVec ι M)) (t : epfVec ι M) :
    (p.mix q).vhat t = p.vhat t * q.vhat t := by
  simp only [vhat,mix_ce,epf_wave_add,mul_ce,ce_mul]

noncomputable def epfTri (h : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M] :
    epLaw (epfVec ι M) := epLaw.tuple (fun _ => (epfGrid h (1:ZMod M)).square)

noncomputable def epfKernel (h : ℕ) (x : epfVec ι M) : ℝ :=
  ∏ i, ‖(epfGrid h (1:ZMod M)).fourier (-(x i))‖^2

lemma epf_kernel_nn (h : ℕ) (x : epfVec ι M) : 0 ≤ epfKernel h x :=
  prod_nonneg fun _ _ => sq_nonneg _

lemma epf_kernel_sum (M : ℕ) [NeZero M] (ι : Type) [Fintype ι] [DecidableEq ι] (hh : 0 < h) (hm : h ≤ M) :
    ∑ y : epfVec ι M, epfKernel h y = ((M:ℝ)/h)^Fintype.card ι := by
  have he : ∑ t : ZMod M, ‖(epfGrid h (1:ZMod M)).fourier (-t)‖^2 = (M:ℝ)/h := by
    refine Eq.trans ?_ (epfGrid_hat_sq M hh hm)
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  unfold epfKernel
  rw [← Fintype.prod_sum (fun _ : ι => fun t : ZMod M =>
    ‖(epfGrid h 1).fourier (-t)‖^2)]
  simp [he,div_pow]

lemma epf_tri_vhat (h : ℕ) (x : epfVec ι M) :
    (epfTri h ι M).vhat x = epfKernel h x := by
  unfold epLaw.vhat epfTri epfWave
  rw [epLaw.tuple_ce (f:=fun i y => stdAddChar (y*x i))]
  have he (i : ι) : (epfGrid h (1:ZMod M)).square.ce (fun y => stdAddChar (y*x i)) =
      ((‖(epfGrid h 1).fourier (-(x i))‖^2:ℝ):ℂ) := epLaw.fourier_square _ _
  simp [epfKernel,he]

lemma epf_tri_mass (hh : 0 < h) (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M] :
    (epfTri h ι M).mass = 1 := by
  have he := epf_tri_vhat h (0 : epfVec ι M)
  simpa [epLaw.vhat,epfWave,epLaw.ce_const,epfKernel,epLaw.fourier_zero,
    epfGrid_mass hh] using he

end EPFVChar

section EPFVHelp
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epf_tri_dual (h : ℕ) (x : epfVec ι M) :
    (((epfTri h ι M).w x):ℂ) =
    (∑ y : epfVec ι M, (epfKernel h y:ℂ)*epfWave (-y) x) / (M:ℂ)^Fintype.card ι := by
  let p := (epfGrid h (1:ZMod M)).square
  have he (i : ι) :
      ∑ y : ZMod M, ((‖(epfGrid h 1).fourier (-y)‖^2:ℝ):ℂ)*stdAddChar (-y*x i) =
      (M:ℂ) * (p.w (x i):ℂ) := by
    refine Eq.trans ?_ (epf_hat_hat (fun t => p.w t) (x i))
    apply sum_congr rfl
    intro t _
    rw [neg_mul,← mul_neg]
    exact congrArg (· * _) ((epfGrid h (1:ZMod M)).fourier_square t).symm
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M)))]
  simp only [epfKernel,epfWave,Pi.neg_apply,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : ι => fun y : ZMod M =>
      ((‖(epfGrid h 1).fourier (-y)‖^2:ℝ):ℂ)*stdAddChar (-y*x i))]
  simp only [he,prod_mul_distrib,prod_const,card_univ]
  rw [mul_comm]
  simp [epfTri,epLaw.tuple,p]

lemma epf_tri_rad (h : ℕ) {x : epfVec ι M} (hx : 0 < (epfTri h ι M).w x) :
    ∀ i, epfLen (x i) ≤ 2*(h:ℝ) := by
  intro i
  have hh := (epLaw.tuple_pos _ _).mp hx i
  rw [epLaw.square,epLaw.mix_pos] at hh
  obtain ⟨a,b,ha,hb,he⟩ := hh
  change 0 < (epfGrid h (1:ZMod M)).w (-b) at hb
  obtain ⟨j,hj,hj'⟩ := epfGrid_pos _ _ ha
  obtain ⟨k,hk,hk'⟩ := epfGrid_pos _ _ hb
  rw [he]
  refine (epf_len_add _ _).trans ?_
  rw [← epf_len_neg b,← hj',← hk',nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  refine (add_le_add (epf_len_cast _) (epf_len_cast _)).trans ?_
  exact_mod_cast (show j+k ≤ 2*h by omega)

lemma epf_grid_one_rad {x : ZMod M} (hx : 0 < (epfGrid h (1:ZMod M)).w x) :
    epfLen x ≤ h := by
  obtain ⟨j,hj,rfl⟩ := epfGrid_pos _ _ hx
  rw [nsmul_eq_mul,mul_one]
  exact (epf_len_cast _).trans (Nat.cast_le.mpr hj.le)

end EPFVHelp

section EPFBox
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

def epfCube (U : ℝ) (x : epfVec ι M) : Prop := ∀ i, epfLen (x i) ≤ U

def epfBox (p : epLaw (epfVec ι M)) (U A : ℝ) : Prop :=
  ∀ z, p.E (fun x => if epfCube U (x-z) then 1 else 0) ≤ A

variable {p q : epLaw (epfVec ι M)} {V : ℝ}

lemma epfBox.nn (hp : epfBox p U A) : 0 ≤ A := by
  refine le_trans ?_ (hp 0)
  exact sum_nonneg fun _ _ => mul_nonneg (p.nn _) (by dsimp only; split <;> norm_num)

lemma epfBox.mono (hp : epfBox p U A) (ha : A ≤ C) : epfBox p U C :=
  fun z => (hp z).trans ha

lemma epfBox.of_mass (p : epLaw (epfVec ι M)) (U : ℝ) : epfBox p U p.mass := by
  intro z
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (p.nn _) (by dsimp only; split <;> norm_num)

lemma epfCube.add {x y : epfVec ι M} (hx : epfCube U x) (hy : epfCube V y) :
    epfCube (U+V) (x+y) :=
  fun i => (epf_len_add _ _).trans (add_le_add (hx i) (hy i))

lemma epfCube.neg {x : epfVec ι M} (hx : epfCube U x) : epfCube U (-x) := by
  intro i
  rw [Pi.neg_apply,epf_len_neg]
  exact hx i

lemma epfCube.mono {x : epfVec ι M} (hx : epfCube U x) (hu : U ≤ V) : epfCube V x :=
  fun i => (hx i).trans hu

lemma epfBox.mix (hp : epfBox p U A) (hq : epfBox q V C)
    (hs : ∀ x, 0 < p.w x → ∀ i, epfLen (x i)+U ≤ V) :
    epfBox (p.mix q) U (A*C) := by
  intro z
  rw [epLaw.mix_comm,epLaw.mix_E]
  refine le_trans (b:=q.E fun y => A*(if epfCube V (y-z) then 1 else 0)) ?_ ?_
  · apply q.E_mono
    intro y _
    split
    next =>
      rw [mul_one]
      simpa only [show ∀ x : epfVec ι M, y+x-z=x-(z-y) from fun _ => by abel] using hp (z-y)
    next h =>
      rw [mul_zero]
      refine le_trans ?_ p.E_zero.le
      apply p.E_mono
      intro x hx
      rw [if_neg]
      intro he
      apply h
      intro i
      rw [show y-z = -x+(y+x-z) by abel,Pi.add_apply,Pi.neg_apply]
      refine (epf_len_add _ _).trans ?_
      rw [epf_len_neg]
      exact (add_le_add_right (he i) _).trans (hs _ hx _)
  rw [epLaw.mul_E]
  exact mul_le_mul_of_nonneg_left (hq _) hp.nn

lemma epfBox.envelope (hp : epfBox p U A) (g : ZMod M → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hs : ∑ x, g x ≤ C)
    (F : ZMod M → ℝ) (hf : ∀ x, 0 ≤ F x)
    (h : ∀ x, F x ≤ ∑ y, g y * (if epfLen (x-y) ≤ U then 1 else 0)) (z : epfVec ι M) :
    p.E (fun x => ∏ i, F ((x-z) i)) ≤ C^Fintype.card ι * A := by
  let G (y : epfVec ι M) := ∏ i, g (y i)
  refine le_trans (b:=p.E fun x => ∑ y : epfVec ι M, G y *
    (if epfCube U (x-(z+y)) then 1 else 0)) ?_ ?_
  · apply p.E_mono
    intro x _
    refine (prod_le_prod₀ (fun _ _ => hf _) (fun i _ => h ((x-z) i))).trans ?_
    rw [Fintype.prod_sum]
    apply sum_le_sum
    intro y _
    rw [prod_mul_distrib]
    apply le_of_eq
    congr 1
    rw [← sub_sub]
    by_cases he : epfCube U (x-z-y)
    · rw [if_pos he]
      exact prod_eq_one fun i _ => if_pos (he i)
    rw [if_neg he]
    obtain ⟨i,hi⟩ := not_forall.mp he
    exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [epLaw.E_sum]
  simp_rw [epLaw.mul_E]
  have hg' (y : epfVec ι M) : 0 ≤ G y := prod_nonneg fun _ _ => hg _
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hp (z+y)) (hg' y))).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hp.nn
  unfold G
  rw [← Fintype.prod_sum (fun _ : ι => g),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hg _) hs _

end EPFBox

section EPFVSplit
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

noncomputable def epfChunk (p : epLaw (epfVec ι M)) (h j : ℕ)
    (z c : epfVec ι M) : ℂ :=
  ∑ t : epfVec ι M, ((epfTri h ι M).w t:ℂ) * p.vhat t * epfWave (-z) t *
    ((epfTri j ι M).w (t-c):ℂ)

def epfChunkLive (p : epLaw (epfVec ι M)) (h j : ℕ) (c : epfVec ι M) : Prop :=
  ∃ t, p.vhat t ≠ 0 ∧ epfCube (2*h) t ∧ epfCube (2*j) (t-c)

lemma epf_chunk_zero (p : epLaw (epfVec ι M)) (h j : ℕ) (z c : epfVec ι M)
    (hc : ¬epfChunkLive p h j c) : epfChunk p h j z c = 0 := by
  apply sum_eq_zero
  intro t _
  rcases ((epfTri h ι M).nn t).eq_or_lt with he|ht
  · rw [← he,Complex.ofReal_zero,zero_mul,zero_mul,zero_mul]
  rcases ((epfTri j ι M).nn (t-c)).eq_or_lt with he|ht'
  · rw [← he,Complex.ofReal_zero,mul_zero]
  have hv : p.vhat t = 0 := by
    by_contra hn
    exact hc ⟨t,hn,epf_tri_rad h ht,epf_tri_rad j ht'⟩
  rw [hv,mul_zero,zero_mul,zero_mul]

lemma epf_chunk_sum (p : epLaw (epfVec ι M)) (h : ℕ) (hj : 0 < j) (z : epfVec ι M) :
    ∑ c, epfChunk p h j z c = (p.E fun x => epfKernel h (x-z) : ℝ) := by
  have he (t : epfVec ι M) :
      ∑ c : epfVec ι M, ((epfTri j ι M).w (t-c):ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    have he := Equiv.sum_comp (Equiv.subLeft t) ((epfTri j ι M).w)
    simp only [Equiv.subLeft_apply] at he
    rw [he]
    exact_mod_cast epf_tri_mass hj ι M
  unfold epfChunk
  rw [sum_comm]
  simp_rw [← mul_sum,he,mul_one]
  rw [← epLaw.ce_ofReal]
  simp_rw [← epf_tri_vhat]
  unfold epLaw.vhat
  rw [epLaw.ce_comm p]
  simp only [sub_eq_add_neg,epf_wave_add,epLaw.ce_mul,epLaw.ce]
  apply sum_congr rfl
  intro t _
  simp only [epf_wave_comm t,epf_wave_add,sum_mul,mul_assoc]

lemma epf_chunk_conv (p : epLaw (epfVec ι M)) (h j : ℕ) (z c : epfVec ι M) :
    epfChunk p h j z c = p.ce (fun x => (epfTri j ι M).ce fun t =>
      ((epfTri h ι M).w (t+c):ℂ) * epfWave (x-z) (t+c)) := by
  rw [epLaw.ce_comm p]
  simp only [sub_eq_add_neg,epf_wave_add,epLaw.mul_ce,epLaw.ce_mul]
  unfold epfChunk
  symm
  apply Fintype.sum_equiv (Equiv.addRight c)
  intro t
  simp only [← sub_eq_add_neg,show (Equiv.addRight c) t = t+c from rfl,add_sub_cancel_right,epLaw.vhat]
  ring

end EPFVSplit
