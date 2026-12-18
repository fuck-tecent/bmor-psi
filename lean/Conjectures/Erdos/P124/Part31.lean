import Conjectures.Erdos.P124.Part30
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPZPush
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

def epzPush (A : ℕ → ℝ) (W V H : ℕ) (D : ℝ) :=
  ∀ a ≤ H, (a = 0 ∨ epzOn A W D a) → 1 ≤ epnMass A (a+W) (a+V)

lemma epz_flow_next (h : epzPush A W (F*W) H D) (hw : 1 ≤ W)
    (hf : 2 ≤ F) (hd : (F:ℝ) ≤ D) (ha : a ≤ H) (ho : a = 0 ∨ epzOn A W D a) :
    ∃ b : ℕ, a+W ≤ b ∧ b+W ≤ a+F*W ∧ epzOn A W D b := by
  have hp := h _ ha ho
  have he := epn_cells A (a+W) W (F-1)
  rw [show a+W+(F-1)*W=a+F*W by
    have := Nat.mul_le_mul_right W (show 1 ≤ F by omega)
    rw [Nat.sub_mul,one_mul]; rw [one_mul] at this; omega] at he
  by_contra! h
  have hl (i : ℕ) (hi : i ∈ range (F-1)) :
      epnMass A (a+W+i*W) (a+W+(i+1)*W) ≤ 1/D := by
    have ht : i+2 ≤ F := by rw [mem_range] at hi; omega
    have hu := Nat.mul_le_mul_right W ht
    rw [add_mul] at hu
    rw [add_mul,one_mul,←add_assoc]
    exact (lt_of_not_ge (h (a+W+i*W) (Nat.le_add_right _ _) (by omega))).le
  have hv := epz_sum_cap hl
  rw [he,mul_one_div,card_range] at hv
  have h₀ : (0:ℝ) < F := by positivity
  have hz : ((F-1:ℕ):ℝ) < F := by exact_mod_cast (show F-1 < F by omega)
  exact (div_lt_one (h₀.trans_le hd) |>.mpr (hz.trans_le hd)).not_ge (hp.trans hv)

lemma epz_flow_count (ha : epfMeans A) (h : epzPush A W (F*W) H D)
    (hw : 1 ≤ W) (hf : 2 ≤ F) (hd : (F:ℝ) ≤ D) (hM : m*(F*W) ≤ H) :
    (m:ℝ)/D ≤ epnMass A 0 H := by
  have he (k : ℕ) (hk : k ≤ m) :
      ∃ b : ℕ, b ≤ k*(F*W) ∧ (b = 0 ∨ epzOn A W D b) ∧
        (k:ℝ)/D ≤ epnMass A 0 (b+W) := by
    induction k with
    | zero => exact ⟨0,by simp,Or.inl rfl,by rw [Nat.cast_zero,zero_div]; exact epn_positive ha (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨a,hal,ha',ht⟩ := ih (by omega)
      have hh := (Nat.mul_le_mul_right (F*W) hk).trans hM
      rw [Nat.succ_mul] at hh
      obtain ⟨b,hb,hb',ho⟩ := epz_flow_next h hw hf hd (by omega : a ≤ H) ha'
      refine ⟨b,by rw [Nat.succ_mul]; omega,Or.inr ho,?_⟩
      rw [Nat.cast_succ,add_div,epn_split _ 0 b (b+W)]
      exact add_le_add (ht.trans (epn_enlarge ha le_rfl hb)) ho
  rcases Nat.eq_zero_or_pos m with hm|hm
  · rw [hm,Nat.cast_zero,zero_div]; exact epn_positive ha (Nat.zero_le _)
  obtain ⟨a,h₀,ho,ht⟩ := he (m-1) (by omega)
  have he' : (m-1)*(F*W)+F*W=m*(F*W) := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  obtain ⟨b,hb,hb',ho'⟩ := epz_flow_next h hw hf hd (by omega : a ≤ H) ho
  rw [epn_split A 0 b H]
  have hc : (m:ℝ) = ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
  rw [hc,add_div]
  exact add_le_add (ht.trans (epn_enlarge ha le_rfl hb))
    (le_trans ho' (epn_enlarge ha (le_refl b) (by omega)))

end EPZPush

section EPZAbs
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_enlarge_n (hL : 1 ≤ L) (hp : 1 ≤ epzN 4 n) :
    epzN 4 (L*n) ≤ 2*L*epzN 4 n := by
  have he : epzLg n ≤ epzLg (L*n) :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.le_mul_of_pos_left _ hL)) _
  have hv := Nat.pow_le_pow_left he 4
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=4) (epz_lg n))
  have h₁ := (Nat.mul_le_mul_left (epzN 4 (L*n)) hv).trans (Nat.div_mul_le_self _ _)
  exact h₁.trans ((Nat.mul_le_mul_left L (epz_quot_hi 4 n hp)).trans_eq (by ring))

lemma epz_abs_compare (F : ℕ) :
    ∀ᶠ n in atTop, ∀ a W : ℕ, P.L ≤ W → a ≤ 2^n → 8*W*2^epzN 2 n ≤ 2^n →
      F * epzN 4 n ≤ P.G W a (8*W*2^epzN 2 n) := by
  filter_upwards [epn_log_scale 1,epz_lg_tend.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*P.C*F))),
    epz_nat_dom 1 4 0] with n he ht hh a W hw ha hv
  rw [one_mul] at he
  rw [pow_zero,mul_one] at hh
  have hs := P.sch.absolute W a n (epzN 2 n) hw ha hv
  by_contra! h
  let t := epzLg n
  let g := P.G W a (8*W*2^epzN 2 n)
  change 4*P.C*F < (t:ℝ) at ht
  have hu : (g:ℝ)+1 ≤ F*(epzN 4 n:ℝ) := by exact_mod_cast h
  have hu' : (Nat.log 2 (n+2):ℝ)+1 ≤ 4*(t:ℝ) := by
    exact_mod_cast (show Nat.log 2 (n+2)+1 ≤ 4*t by unfold t epzLg; omega)
  have hc := P.cpos
  have hw' : (0:ℝ) < t := by exact_mod_cast epz_lg n
  have h₀ : (0:ℝ) < epzN 4 n := by exact_mod_cast hh
  have hg := epz_nat_gap 2 2 n
  have hh : (epzN 4 n:ℝ)*t^2 ≤ epzN 2 n := by exact_mod_cast hg
  have hs' := hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hc.le) hu' (by positivity)
    (by positivity))
  linarith only [hs',hh,mul_lt_mul_of_pos_right ht (mul_pos h₀ hw')]

lemma epz_abs_pow (hL : 1 ≤ L) :
    ∀ᶠ n in atTop, ∀ a W : ℕ, P.L ≤ W → a ≤ 2^n → 8*W*2^epzN 2 n ≤ 2^n →
      P.R^(P.G W a (8*W*2^epzN 2 n)) * epzTarget (L*n) ≤ 1 := by
  obtain ⟨F,_,hF⟩ := epz_shrink P.rpos P.rlt
  filter_upwards [epz_abs_compare P (F*(2*L)),epz_nat_dom 1 4 0] with n hh hn a W hw ha hv
  have h₀ : 1 ≤ epzN 4 n := by simpa using hn
  have hg : F*epzN 4 (L*n) ≤ P.G W a (8*W*2^epzN 2 n) :=
    (Nat.mul_le_mul_left F (epz_enlarge_n hL h₀)).trans (by rw [←mul_assoc]; exact hh _ _ hw ha hv)
  unfold epzTarget
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one P.rpos.le P.rlt.le hg)
    (by positivity : 0 ≤ (2:ℝ)^epzN 4 (L*n))).trans ?_
  rw [pow_mul,←mul_pow,mul_comm]
  exact pow_le_one₀ (by have := P.rpos; positivity) hF.le

lemma epz_abs_bill {a W v u : ℕ} (hw : P.L ≤ W) (hv : W ≤ v)
    (hu : a+v ≤ u) (hh : u ≤ 2^n) (hm : epzCum P.A n ≤ epzTarget n)
    (hp : P.R^(P.G W a v) * epzTarget n ≤ 1) :
    epzBill P.A P.G P.R W a u ≤ epnMass P.A (a+W) (a+v) + 1 := by
  refine (epz_partial P hw hv hu).trans (add_le_add_right ?_ _)
  have hk : epnMass P.A (a+v) u ≤ epzTarget n :=
    (epn_enlarge P.ha (Nat.zero_le _) hh).trans hm
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hk (pow_nonneg P.rpos.le (P.G W a v))).trans hp)
  rw [←epz_total hu,mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one P.rpos.le P.rlt.le (P.sch.mono W a ?_)) (P.inc x)
  have := (mem_Ico.mp hx).1
  omega

end EPZAbs

section EPZFinalTest
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

lemma epz_sizes (L : ℕ) :
    ∀ᶠ n in atTop, let W := (2:ℕ)^(n/4); let d := epzN 2 n
      L ≤ W ∧ W ≤ 2^n ∧ 2^n ≤ W^10 ∧ 3 ≤ d ∧
      2^(n/4)*(8*W*2^d) ≤ 2^n ∧ epzTarget n ≤ (2:ℝ)^(n/4)/2^(2*d) := by
  filter_upwards [eventually_ge_atTop (4*L+32),epz_lg_tend.eventually
    (eventually_ge_atTop 8),epz_nat_dom 3 2 0] with n hn ht hh
  have hd : 3 ≤ epzN 2 n := by simpa using hh
  have h₀ : epzN 2 n * 64 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _
      (show 64 ≤ epzLg n^2 by nlinarith)) (Nat.div_mul_le_self _ _)
  have h₁ : epzN 4 n ≤ epzN 2 n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=2) (epz_lg n))).trans (epz_nat_gap 2 2 n)
  refine ⟨le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.pow_le_pow_right (by decide) (by omega),?_,hd,?_,?_⟩
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [le_div_iff₀ (by positivity),epzTarget,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma epz_final_fire (L : ℕ) :
    ∀ᶠ n in atTop, let W := (2:ℕ)^(n/4); let d := epzN 2 n
      ∃ K : ℕ, K ≤ W ∧ P.M * epfLL (2^(L*n)) ≤ K ∧
        P.M * (3 + Real.log (2*(2:ℝ)^(2*d))) ≤ K ∧
        ∀ a ≤ 2^n, ¬epvMiss P.B a W K := by
  obtain ⟨T,hT⟩ := exists_nat_gt (8*P.M)
  have hm := P.mpos
  have ht : 1 ≤ T := by
    have : (0:ℝ) < T := by linarith
    exact_mod_cast this
  filter_upwards [epz_sizes 0,P.tim.absolute,epn_log_scale L,epn_log_scale 1,epz_nat_dom 1 2 1,
    epz_lg_tend.eventually (eventually_ge_atTop (4*P.E*T)),
    epz_lg_tend.eventually (eventually_ge_atTop 2)] with n hp hu he he' hd ht' ht₂
  obtain ⟨_,hw,hw',hd',_,_⟩ := hp
  let d := epzN 2 n
  let K := T*d
  rw [pow_one,one_mul] at hd
  rw [one_mul] at he'
  have hk : P.E*K*(Nat.log 2 (n+2)+1) ≤ n := by
    refine le_trans ?_ (show d*epzLg n^2 ≤ n from Nat.div_mul_le_self _ _)
    have h₁ : Nat.log 2 (n+2)+1 ≤ 4*epzLg n := by unfold epzLg; omega
    refine (Nat.mul_le_mul_left _ h₁).trans ?_
    have h₂ := Nat.mul_le_mul_right (d*epzLg n) ht'
    unfold K
    linarith only [h₂]
  have hk' : K ≤ n :=
    (Nat.le_mul_of_pos_left K P.tim.pos).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans hk)
  have hd'' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from le_trans (by decide) hd')
  have hd₀ := zero_lt_one.trans_le hd''
  have he'' : 8*P.M*d ≤ (K:ℝ) := by
    unfold K; rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hT.le hd₀.le
  refine ⟨K,?_,?_,?_,fun a ha => not_not.mpr (hu a _ K ha hw hw' hk)⟩
  · have hh : n ≤ 2^(n/4) := by
      have hh := epz_lg_hi n
      have hr : epzLg n ≤ n/4 := by
        have h₁ : epzN 2 n*4 ≤ n := by
          refine le_trans (Nat.mul_le_mul_left _ (show 4 ≤ epzLg n^2 by
            nlinarith only [ht₂])) (Nat.div_mul_le_self _ _)
        omega
      exact (Nat.le_succ n).trans (hh.trans (Nat.pow_le_pow_right (by decide) hr))
    exact hk'.trans hh
  · have hh : (Nat.log 2 (L*n+2):ℝ)+2 ≤ 4*d := by
      exact_mod_cast he.trans (Nat.mul_le_mul_left _ hd)
    exact (mul_le_mul_of_nonneg_left ((epn_loglog (le_refl ((2:ℕ)^(L*n)))).trans hh)
      hm.le).trans (by linarith only [he'',mul_pos hm hd₀])
  · rw [←pow_succ',Real.log_pow]
    push_cast
    have hh : ((2:ℝ)*d+1)*Real.log 2 ≤ 2*d+1 :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hh 3) hm.le).trans
      (by linarith only [he'',mul_le_mul_of_nonneg_left hd'' hm.le,hm])

end EPZFinalTest

section EPZClose
open Finset Filter
open scoped Classical

variable {A : ℕ → ℝ} {a b d m n u v W V K Q J x y h i j : ℕ} {C D Z R : ℝ}
variable (P : epzPack) {s : Finset ℕ} {g q L H F t : ℕ} {M X Y z : ℝ}

theorem epz_false (hi : epzInitial P.A) : False := by
  obtain ⟨L,hL,h₀⟩ := epz_terminal P
  obtain ⟨N,hN⟩ := eventually_atTop.1 (epz_global_bound P hi)
  obtain ⟨n,he,hs,hf,ha,hn,hn'⟩ := (h₀.and ((epz_sizes P.L).and
    ((epz_final_fire P L).and ((epz_abs_pow P (show 1 ≤ L+1 by omega)).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop 1)))))).exists
  let W := (2:ℕ)^(n/4)
  let d := epzN 2 n
  let F := (8:ℕ)*2^d
  let D := (2:ℝ)^(2*d)
  obtain ⟨hl,hw,hv,hd,hc,hc'⟩ := hs
  obtain ⟨K,hK,hl',hl'',hF⟩ := hf
  have heq : F*W = 8*W*2^d := by unfold F; ring
  change W*(8*W*2^d) ≤ 2^n at hc
  rw [←heq] at hc
  have hw₀ : 0 < W := Nat.two_pow_pos _
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hfd : (F:ℝ) ≤ D := by
    unfold F D
    push_cast
    rw [show (8:ℝ)=2^3 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by change 3 ≤ d at hd; omega)
  have hfm : 2 ≤ F := (by decide : 2 ≤ 8).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hs : F*W ≤ 2^n := (Nat.le_mul_of_pos_left _ hw₀).trans hc
  have hv : 2^n ≤ (2:ℕ)^(L*n) := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by omega))
  have hp : epzPush P.A W (F*W) (2^n) D := by
    intro a ha' ho
    have hu := P.lower a W (2^(L*n)) K D 3 hl (epz_span_high hL hn' hw)
      hK hD hl' hl'' (hF _ ha') ho
    have hh := he W a hl hw ha'
    have h₁ : a+2^(L*n) ≤ (2:ℕ)^((L+1)*n) := by
      rw [add_mul,one_mul]
      refine le_trans (by omega : a+2^(L*n) ≤ 2*2^(L*n)) ?_
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : N ≤ (L+1)*n := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h₃ := ha a W hl ha' (by rwa [←heq])
    rw [←heq] at h₃
    have ht := epz_abs_bill P hl (Nat.le_mul_of_pos_left W (by omega : 0 < F))
      (Nat.add_le_add_left (hs.trans hv) a) h₁ (hN _ h₂).le h₃
    rw [Nat.cast_pow,Nat.cast_ofNat] at hu
    linarith only [hu,hh,ht]
  have hh := epz_flow_count P.ha hp hw₀ hfm hfd hc
  rw [show (W:ℝ) = 2^(n/4) by unfold W; push_cast; rfl] at hh
  exact (hN n hn).not_ge (hc'.trans hh)

theorem epz_trip {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hd : d = 6 ∨ d = 7) (he : B = {81,4,d}) (ha : epfMeans A)
    (hh : epfTripChain B i A d) (hi : epzInitial A) : False := by
  obtain ⟨P,hP⟩ := epz_pack hb hd he ha hh
  exact epz_false P (by rwa [hP])

end EPZClose

section EPHPin
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

lemma eph_ray (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 0 ≤ δ)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ n p : ℕ, 0 < n → ‖n • eaRay a d‖ ≤ δ/(a:ℝ)^p →
      p ≤ E*epzLg (n+2) := by
  obtain ⟨K,hK,hg⟩ := evPair_bound hd (epf_pair_gap ha hd
    (fun i j hi _ => hind i j hi)) 0
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hl := Real.log_pos hd'
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((d:ℝ)*Real.log d*δ) ha'
  refine ⟨M+K*(a+2),by nlinarith,fun n p hn ht => ?_⟩
  let L := epzLg (n+2)
  have hL : 1 ≤ L := epz_lg _
  have hL' := Nat.le_mul_of_pos_right M hL
  rw [add_mul]
  by_cases hp : p ≤ M
  · exact (hp.trans hL').trans (Nat.le_add_right _ _)
  obtain ⟨j,hj⟩ := ea_power_approx ha hd n
  let z := Nat.dist (a^n) (d^j)
  have hw : 2^(p-M)*z ≤ a^n := by
    refine (Nat.mul_le_mul_right z (Nat.pow_le_pow_left ha (p-M))).trans ?_
    have he : (a:ℝ)^(p-M)*(z:ℝ) ≤ (a:ℝ)^n := calc
      _ ≤ (a:ℝ)^(p-M)*(d*(a:ℝ)^n*(Real.log d*(δ/(a:ℝ)^p))) :=
        mul_le_mul_of_nonneg_left (hj.trans (by gcongr)) (by positivity)
      _ = (a:ℝ)^n * ((d:ℝ)*Real.log d*δ)/(a:ℝ)^M := by
        rw [← Nat.sub_add_cancel (by omega : M ≤ p)]
        rw [Nat.add_sub_cancel,pow_add]
        field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left hM.le (by positivity))
    exact_mod_cast he
  have hj' : j ≤ 2^(L+a) := by
    have hz := (Nat.le_mul_of_pos_left z (Nat.two_pow_pos _)).trans hw
    have he : 2^j ≤ 2^(a*n+1) := by
      rw [pow_succ,pow_mul]
      apply (Nat.pow_le_pow_left hd j).trans
      refine le_trans (show d^j ≤ a^n*2 by unfold z Nat.dist at hz; omega) ?_
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    refine ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he).trans ?_
    rw [add_comm L a,pow_add]
    have hn' : n+1 ≤ 2^L := le_trans (by omega) (epz_lg_hi (n+2))
    exact (by nlinarith : a*n+1 ≤ a*(n+1)).trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le hn')
  have hn' : n ≤ 2^(L+a) := (le_trans (by omega) (epz_lg_hi (n+2))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right L a))
  have hg' := hg n j (L+a) (p-M) (by omega) (by omega) (by omega)
    (hw.trans (Nat.le_add_right _ _))
  have he : L+a+1 ≤ (a+2)*L := by nlinarith
  have hh := hg'.trans (Nat.mul_le_mul_left K he)
  rw [←Nat.mul_assoc] at hh
  change p ≤ M*L+K*(a+2)*L
  omega

end EPHPin

section EPHRay
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

def ephTime (a n : ℕ) := Nat.log 2 (a^n)

lemma eph_time_add (ha : 2 ≤ a) (n m : ℕ) :
    ephTime a n + m ≤ ephTime a (n+m) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) (Nat.pow_le_pow_left ha m)

lemma eph_time_le (ha : 2 ≤ a) (n : ℕ) : n ≤ ephTime a n :=
  Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left ha n)

def ephRay (a d : ℕ) (δ : ℝ) (t p : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ t = ephTime a n ∧ ‖n • eaRay a d‖ ≤ δ/(a:ℝ)^p

lemma eph_pin (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 0 ≤ δ)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) :
    ∃ E : ℕ, ∀ b : ℕ, 1 ≤ b → ∃ Y : epzPin, Y.E = E ∧ Y.D = b ∧ Y.Q = ephRay a d δ := by
  obtain ⟨E,hE,h⟩ := eph_ray ha hd (by positivity : 0 ≤ 2*δ) hind
  refine ⟨E,fun b hb => ⟨⟨b,E,ephRay a d δ,hb,hE,?_,?_⟩,rfl,rfl,rfl⟩⟩
  · rintro t p ⟨n,hn,rfl,ht⟩
    apply (h n p hn (ht.trans (by gcongr; linarith))).trans
    exact Nat.mul_le_mul_left E (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right (eph_time_le ha n) _)) _)
  · rintro t u p q ⟨n,hn,rfl,ht⟩ ⟨m,hm,rfl,hu⟩ he
    have hl : n < m := by
      by_contra! hle
      have hh := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_right (by omega : 0 < a) hle)
      unfold ephTime at he
      omega
    have hj : m-n ≤ ephTime a m-ephTime a n := by
      have hh := eph_time_add ha n (m-n)
      rw [Nat.add_sub_of_le hl.le] at hh
      omega
    apply (h (m-n) (min p q) (by omega) ?_).trans
    · exact Nat.mul_le_mul_left E (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right hj _)) _)
    rw [sub_nsmul _ hl.le,←sub_eq_add_neg]
    apply (norm_sub_le _ _).trans
    have ha' : (1:ℝ) < a := by exact_mod_cast ha
    rw [two_mul,add_div]
    exact add_le_add (hu.trans (div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_right₀ ha'.le (min_le_right p q))))
      (ht.trans (div_le_div_of_nonneg_left hc (by positivity)
        (pow_le_pow_right₀ ha'.le (min_le_left p q))))

def ephShadow (Y : epzPin) (B C t : ℕ) :=
  ∃ (j p : ℕ), j ≤ C*p ∧ B ≤ p ∧ Y.Q (t+j) p

lemma eph_shadow {Y : epzPin} {c : ℝ} (ha : 2 ≤ a) (hY : Y.Q = ephRay a d δ)
    (hc : c ≤ δ) (hb : 1 ≤ B) (h₁ : 2^t ≤ a^n) (h₂ : a^n ≤ 2^(t+a))
    (hf : epkNear (eaRay a d) a c B n) : ephShadow Y B (2*a) t := by
  obtain ⟨m,hm,hf⟩ := hf
  let T := ephTime a (n+m)
  have he : t ≤ T := Nat.le_log_of_pow_le (by decide)
    (h₁.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have ht : T ≤ t+2*a*m := by
    have h : 2^T ≤ 2^(t+a+a*m) := by
      apply (Nat.pow_log_le_self _ (by positivity : a^(n+m) ≠ 0)).trans
      rw [pow_add a,pow_add 2 _ (a*m),pow_mul]
      exact Nat.mul_le_mul h₂ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le m)
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    nlinarith
  refine ⟨T-t,m,by omega,hm,?_⟩
  rw [Nat.add_sub_of_le he,hY]
  exact ⟨n+m,by omega,rfl,hf.trans (div_le_div_of_nonneg_right hc (by positivity))⟩

end EPHRay

section EPHLayer
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

variable (Y : epzPin) {E : ℕ}

lemma eph_depth (C E : ℕ) :
    ∀ᶠ j : ℕ in atTop, (C+1)*(E*(Nat.log 2 (j*(j+1)+2)+1)) < j := by
  filter_upwards [epf_dom_log_nat 1 ((C+1)*E*4),eventually_ge_atTop 2] with j hj hj'
  rw [pow_one] at hj
  let L := epzLg j
  have hh : j*(j+1)+2 ≤ 2^(2*L) := calc
    _ ≤ (j+1)^2 := by nlinarith
    _ ≤ (2^L)^2 := Nat.pow_le_pow_left (epz_lg_hi j) _
    _ = _ := by rw [←pow_mul,mul_comm L]
  have hl := Nat.log_mono_right (b:=2) hh
  rw [Nat.log_pow (by decide)] at hl
  have hL : Nat.log 2 (j*(j+1)+2)+1 < 4*L := by have := epz_lg j; unfold L at *; omega
  by_cases he : E = 0
  · simp [he]; omega
  rw [←mul_assoc]
  apply (Nat.mul_lt_mul_of_pos_left hL (by positivity : 0 < (C+1)*E)).trans_le
  rwa [←mul_assoc]

noncomputable def ephLayer (Y : epzPin) (B C a X d : ℕ) := eaSet (Ico a (a+X)) (fun t =>
  ∃ p : ℕ, d ≤ C*p ∧ B ≤ p ∧ Y.Q (t+d) p)

variable {X : ℕ}

lemma eph_layer (hY : Y.E = E) (hb : 1 ≤ B)
    (hl : (C+1)*(E*(Nat.log 2 ((B+d)*(B+d+1)+2)+1)) < B+d) (a X : ℕ) :
    ((ephLayer Y B C a X d).card:ℝ) ≤
      (E+1:ℝ)+3*X*(E+1:ℝ)/((B+d:ℝ)*(B+d+1)) := by
  let V := (B+d)*(B+d+1)
  let S := ephLayer Y B C a X d
  have hV : 0 < V := by unfold V; positivity
  have he (t : Finset ℕ) (ht : t ⊆ S) (hv : epvWindow V t) : t.card ≤ E+1 := by
    apply epz_card_interval
    intro x hx y hy
    by_contra! h
    obtain ⟨_,p,hp,hB,hQ⟩ := ea_mem.mp (ht hx)
    obtain ⟨_,q,hq,hB',hQ'⟩ := ea_mem.mp (ht hy)
    have hh := Y.gap (x+d) (y+d) p q hQ hQ' (by omega)
    rw [hY,Nat.add_sub_add_right] at hh
    have hh' : min p q ≤ E*(Nat.log 2 (V+2)+1) := hh.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (hv x hx y hy) _)) _))
    exact hl.not_ge (le_trans (show B+d ≤ (C+1)*min p q by
      rcases le_total p q with h|h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith) (Nat.mul_le_mul_left _ hh'))
  have hs : epvWindow X S := by
    intro x hx y hy
    have h := mem_Ico.mp (ea_mem.mp hx).1
    have h' := mem_Ico.mp (ea_mem.mp hy).1
    omega
  rcases le_total V X with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast epz_count_share hs hV h (E+1) he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact_mod_cast he S (Subset.refl _) (fun x hx y hy => (hs x hx y hy).trans h)

lemma eph_telescope (hb : 1 ≤ B) (J : ℕ) :
    (∑ d ∈ range J, 1/((B+d:ℝ)*(B+d+1))) ≤ 1/(B:ℝ) := by
  have hs : (∑ d ∈ range J, 1/((B+d:ℝ)*(B+d+1))) =
      ∑ d ∈ range J, (1/((B:ℝ)+d) - 1/((B:ℝ)+(d+1:ℕ))) := by
    apply sum_congr rfl
    intro i hi
    push_cast
    rw [←add_assoc]
    field_simp
    ring
  rw [hs,sum_range_sub' (fun d : ℕ => 1/((B:ℝ)+d))]
  simp only [Nat.cast_zero,add_zero]
  exact sub_le_self _ (by positivity)

end EPHLayer

section EPHTotal
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

variable (Y : epzPin) {E X : ℕ}

lemma eph_total (hY : Y.E = E) (hb : 1 ≤ B)
    (hl : ∀ j ≥ B, (C+1)*(E*(Nat.log 2 (j*(j+1)+2)+1)) < j)
    (hB : 6*r*(E+1) ≤ B) (hJ : 2*r*(E+1)*J ≤ X)
    (hs : ∀ t ∈ Ico a (a+X), ∀ d p, d ≤ C*p → B ≤ p → Y.Q (t+d) p → d < J) :
    r*epjVisits (ephShadow Y B C) X a ≤ X := by
  let S := eaSet (Ico a (a+X)) (ephShadow Y B C)
  let T := ephLayer Y B C a X
  have h : S ⊆ (range J).biUnion T := by
    intro t ht
    obtain ⟨ht,d,p,hd,hp,hQ⟩ := ea_mem.mp ht
    exact mem_biUnion.mpr ⟨d,mem_range.mpr (hs t ht _ _ hd hp hQ),ea_mem.mpr ⟨ht,p,hd,hp,hQ⟩⟩
  have he : (S.card:ℝ) ≤
      ∑ d ∈ range J, ((E+1:ℝ)+3*X*(E+1:ℝ)/((B+d:ℝ)*(B+d+1))) := by
    have hh : S.card ≤ ∑ d ∈ range J, (T d).card := (card_le_card h).trans card_biUnion_le
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun d _ => eph_layer Y hY hb (hl (B+d) (by omega)) a X
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at he
  have h₁ := mul_le_mul_of_nonneg_left (eph_telescope hb J)
    (by positivity : 0 ≤ 3*(X:ℝ)*(E+1:ℝ))
  rw [mul_sum] at h₁
  simp only [← mul_div_assoc,mul_one] at h₁
  have h₂ : (r:ℝ)*(3*X*(E+1:ℝ)/(B:ℝ)) ≤ X/2 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : 6*(r:ℝ)*(E+1:ℝ) ≤ B := by exact_mod_cast hB
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) X)]
  have h₃ : 2*(r:ℝ)*(E+1:ℝ)*J ≤ X := by exact_mod_cast hJ
  have h₄ : (r:ℝ)*S.card ≤ X := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) r),h₂,h₃]
  exact_mod_cast h₄

lemma eph_offset (hL : 1 ≤ L) (hd : Y.D = 4*L*(C+1))
    (hX : Y.D*(n+1)^3 ≤ X) (hs : Y.Safe a n)
    (ht : t ∈ Ico a (a+X)) (h : d ≤ C*p) (hq : Y.Q (t+d) p) :
    d < X/L := by
  have h₁ := hs (t+d) (by have := (mem_Ico.mp ht).1; omega) p hq
  have h₂ : t+d-(a+2^n) ≤ X+d := by have := mem_Ico.mp ht; have := Nat.zero_le (2^n); omega
  have h₃ : Y.D*(n^3+1) ≤ X :=
    (Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le n] : n^3+1 ≤ (n+1)^3)).trans hX
  have h₄ : d ≤ L*d := Nat.le_mul_of_pos_left _ hL
  rw [hd] at h₁ h₃
  have h₅ : L*(d+1) ≤ X := by
    nlinarith only [h₁,h₂,h₃,h₄,Nat.mul_le_mul_left L h,Nat.zero_le (L*p),Nat.zero_le (L*C)]
  exact (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])

lemma eph_few (hr : 1 ≤ r) (C R : ℕ) {Q' : ℕ → ℕ → Prop}
    (hy : ∀ b : ℕ, 1 ≤ b → ∃ Y : epzPin, Y.E = E ∧ Y.D = b ∧ Y.Q = Q') :
    ∃ (Y : epzPin) (B : ℕ), Y.Q = Q' ∧ 1 ≤ B ∧
      ∀ᶠ n in atTop, ∀ a X : ℕ, 2^n ≤ R*X → Y.Safe a n →
        r*epjVisits (ephShadow Y B C) X a ≤ X := by
  let L := 2*r*(E+1)
  have hL : 1 ≤ L := by unfold L; exact Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨Y,hY,hd,hq⟩ := hy (4*L*(C+1)) (Nat.succ_le_iff.mpr (by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eph_depth C E)
  refine ⟨Y,B+6*r*(E+1)+1,hq,by omega,?_⟩
  filter_upwards [epf_dom_pow_nat 3 (R*Y.D)] with n hn a X hx hs
  have hR : 0 < R := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le hx)
  have hX : Y.D*(n+1)^3 ≤ X :=
    Nat.le_of_mul_le_mul_left (by rw [←mul_assoc]; exact hn.trans hx) hR
  apply eph_total Y hY (by omega) (fun j hj => hB j (by omega)) (by omega) (Nat.mul_div_le X L)
  exact fun _ ht _ _ hh _ h => eph_offset Y hL hd hX hs ht hh h

end EPHTotal

section EPHFreq
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

def ephBoth (e : ℕ → Prop) (G j : ℕ) := e j ∨ e (j-G)

def ephFrequent (D : Finset ℕ) (G J K : ℕ) (e : ℕ → Prop) :=
  ∀ᶠ i in atTop, epjGap (epjMark D G) J i → J ≤ K*epjVisits (ephBoth e G) J i

lemma eph_freq {e P : ℕ → Prop} (hd : ∀ d ∈ D, 3 ≤ d) (ha : 2 ≤ a)
    (hL : 1 ≤ L) (hl : L ≤ 2^G) (hh : 1 ≤ h) (hp : ∀ t, h ≤ K*epjVisits P h t)
    (hu : ∀ᶠ n in atTop, P n → ¬e (epjIndex a n) → eaUsable D 0 L (a^n))
    (hf : ∀ j, ¬epkOk D G j → e (j-G)) :
    ephFrequent D G (1+a*(h+1)) (4*a*K) e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  let J := 1+a*(h+1)
  filter_upwards [eventually_gt_atTop (a*(N+2))] with i hi hg
  let t := epkIndex a 0 (i+1)
  have ht : N+2 ≤ t := by
    have hh := epk_at (j:=i+1) ha (Nat.zero_le _)
    rw [Nat.sub_zero] at hh
    by_contra! h
    have he := hh.1.trans ((Nat.pow_le_pow_right (by omega : 0 < a) h.le).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le (N+2)))
    rw [←pow_mul] at he
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
    omega
  have hc : epjVisits P h t ≤ epjVisits (ephBoth e G) J i := by
    apply card_le_card_of_injOn (epjIndex a)
    · intro n hn
      obtain ⟨hn,hp⟩ := ea_mem.mp hn
      have hw := epj_window ha hn
      have h₀ : t ≤ n := (mem_Ico.mp hn).1
      refine ea_mem.mpr ⟨hw,?_⟩
      by_contra! hx
      obtain ⟨he,hf'⟩ := not_or.mp hx
      have ho : epkOk D G (epjIndex a n) := of_not_not (fun h => hf' (hf _ h))
      obtain ⟨h₁,_,h₂,h₃⟩ := epj_index ha (by omega : 1 ≤ n)
      exact hg _ hw (epj_mark hd (hN n (by omega) hp he) hL hl (by omega) h₂ h₃ ho)
    · intro n hn m hm he
      have hn' : t ≤ n := (mem_Ico.mp (ea_mem.mp hn).1).1
      have hm' : t ≤ m := (mem_Ico.mp (ea_mem.mp hm).1).1
      rcases lt_trichotomy n m with h|h|h
      · exact ((epj_index_strict ha (by omega) h).ne he).elim
      · exact h
      · exact ((epj_index_strict ha (by omega) h).ne he.symm).elim
  have h₁ := (hp t).trans (Nat.mul_le_mul_left K hc)
  apply (show J ≤ 4*a*h by unfold J; nlinarith).trans
  rw [Nat.mul_assoc (4*a) K]
  exact Nat.mul_le_mul_left _ h₁

end EPHFreq

section EPHWatch
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

variable {X N : ℕ} {e : ℕ → Prop}

lemma eph_both (hG : G ≤ N) (hn : N ≤ X) (hj : J ≤ X) (e : ℕ → Prop) (a : ℕ) :
    epjVisits (ephBoth e G) (X+J) (a+N) ≤ 2*epjVisits e (3*X) a := by
  let S := eaSet (Ico (a+N) (a+N+(X+J))) (ephBoth e G)
  let T := eaSet (Ico a (a+3*X)) e
  have he : S ⊆ T ∪ T.image (fun i => i+G) := by
    intro i hi
    obtain ⟨hi,h⟩ := ea_mem.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    apply mem_union.mpr
    rcases h with h | h
    · exact Or.inl (ea_mem.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h⟩)
    exact Or.inr (mem_image.mpr ⟨i-G,ea_mem.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h⟩,by omega⟩)
  apply (card_le_card he).trans
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma eph_average {P : ℕ → Prop}
    (hj : 1 ≤ J) (hx : ∀ i ≥ a, P i → J ≤ K*epjVisits e J i) :
    epjVisits P X a ≤ K*epjVisits e (X+J) a := by
  let S := eaSet (Ico a (a+X)) P
  have hs : ∑ i ∈ S, epjVisits e J i ≤ J*epjVisits e (X+J) a := by
    simp_rw [epj_visits e J]
    rw [sum_comm]
    apply (sum_le_card_nsmul _ _ _ (fun k hk => ?_)).trans
    · rw [card_range]; exact le_rfl
    · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply card_le_card_of_injOn (fun i => i+k)
      · intro i hi
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        have h := mem_Ico.mp (ea_mem.mp hi).1
        have := mem_range.mp hk
        exact ea_mem.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega,by dsimp; omega⟩,he⟩
      exact fun _ _ _ _ hij => Nat.add_right_cancel hij
  apply Nat.le_of_mul_le_mul_right _ hj
  calc S.card*J
    _ = ∑ _ ∈ S, J := by simp [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, K*epjVisits e J i := sum_le_sum fun i hi =>
      hx i (mem_Ico.mp (ea_mem.mp hi).1).1 (ea_mem.mp hi).2
    _ ≤ K*(J*epjVisits e (X+J) a) := by rw [←mul_sum]; exact Nat.mul_le_mul_left K hs
    _ = _ := by ring

def ephWatch (D : Finset ℕ) (G r R : ℕ) (Y : epzPin) :=
  ∃ J N : ℕ, 1 ≤ J ∧ ∀ᶠ n in atTop, ∀ a X : ℕ, 2^n ≤ R*X → Y.Safe a n →
    r*epjVisits (fun i => ¬epkOk D G i) X (a+N) ≤ X ∧
    r*epjVisits (epjGap (epjMark D G) J) X (a+N) ≤ X

lemma eph_watch_of_freq {Y : epzPin} (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hf : ∀ j, ¬epkOk D G j → e (j-G)) (hh : ephFrequent D G J K e)
    (hv : ∀ᶠ n in atTop, ∀ a X : ℕ, 2^n ≤ R*X → Y.Safe a n →
      (6*r*K)*epjVisits e X a ≤ X) : ephWatch D G r R Y := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hh
  let N := G+J+M
  refine ⟨J,N,hJ,?_⟩
  filter_upwards [hv,eventually_ge_atTop (R*N)] with n hn hn' a X hx hs
  have hN : N ≤ X := by
    have hr : 0 < R := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos _).trans_le hx)
    exact Nat.le_of_mul_le_mul_left (hn'.trans (Nat.lt_two_pow_self.le.trans hx)) hr
  have he := hn a (3*X) (hx.trans (Nat.mul_le_mul_left _ (by omega))) hs
  let V := epjVisits (ephBoth e G) (X+J) (a+N)
  have hh : r*(K*V) ≤ X := by
    have h₁ : V ≤ 2*epjVisits e (3*X) a :=
      eph_both (by unfold N; omega) hN (by unfold N at *; omega) e a
    have h₂ := Nat.mul_le_mul_left (r*K) h₁
    linarith only [h₂,he]
  refine ⟨le_trans (Nat.mul_le_mul_left r ?_) hh,le_trans (Nat.mul_le_mul_left r ?_) hh⟩
  · apply le_trans _ (Nat.le_mul_of_pos_left V hK)
    apply card_le_card
    intro i hi
    obtain ⟨hi,hf'⟩ := ea_mem.mp hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact ea_mem.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,Or.inr (hf _ hf')⟩
  exact eph_average hJ (fun i hi => hM i (by unfold N at hi; omega))

end EPHWatch

section EPHAlign
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

theorem eph_watch (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) (hr : 1 ≤ r) (R : ℕ) :
    ∃ Y : epzPin, ∀ᶠ G in atTop, ephWatch D G r R Y := by
  have hs' : 1 ≤ eaSigma D := by rw [ea_sigma]; exact_mod_cast hs
  have hD : D.Nonempty := by
    by_contra! h
    norm_num [h] at hs
  let a := D.min' hD
  let M := D.sup id
  have ha : a ∈ D := min'_mem _ _
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  have h3 : D = {3,4,7} → a = 3 := by
    intro he
    exact le_antisymm (min'_le _ _ (by rw [he]; simp)) (hd _ ha)
  have hm (d : ℕ) (h : d ∈ D) : d ≤ M := le_sup (f:=id) h
  have hm' : 1 ≤ M := by have := hm _ ha; omega
  obtain ⟨H,δ,τ,ε,h,hmodel,hpow⟩ := eu_model_params hd hs hg ha' hm'
  obtain ⟨z,s,hwell,hr,hr'⟩ := eu_center hd hs' hg ha h3 h
  obtain ⟨L,hL⟩ := exists_nat_gt (2/τ)
  have hL' : (2:ℝ) ≤ (L+1:ℕ)*τ := by
    rw [← div_le_iff₀ h.ht]
    exact hL.le.trans (by exact_mod_cast Nat.le_succ L)
  have hev := eu_eventual (k:=0) hd hs' ha hm h hmodel hwell hr hr' hL'
  let C : ℝ := 2*(4*M)*a
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨d,hD',hind⟩ := ea_independent hg ha'
  have hd' : 2 ≤ d := by have := hd _ hD'; omega
  have hv : ∀ k : ℕ, 0 < k → k • eaRotation D a ≠ 0 := by
    intro k hk he
    exact ea_not_torsion ha' hd' hind k hk (congrFun he ⟨d,hD'⟩)
  obtain ⟨K,hK,hK'⟩ := ea_local _ hv ha' hC h.he h.he' hpow z
  obtain ⟨E,hE⟩ := eph_pin ha' hd' hC hind
  let K' := 4*a*(4*K)
  have hk : 1 ≤ K' := Nat.succ_le_iff.mpr (by unfold K'; positivity)
  obtain ⟨Y,B,hY,hB,hv'⟩ := eph_few (r:=6*r*K') (by nlinarith) (2*a) R hE
  obtain ⟨N,hN⟩ := hK' B
  let P := eaShort (eaRotation D a) a C ε H z B
  let e := ephShadow Y B (2*a)
  let W := 4*(N+1)
  have hp : ∀ t, W ≤ 4*K * epjVisits P W t := by
    intro t
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (hN t _ (by omega))
  have hu : ∀ᶠ n in atTop, P n → ¬e (epjIndex a n) → eaUsable D 0 (L+1) (a^n) := by
    filter_upwards [hev,eventually_ge_atTop 1] with n hn hn' hs he
    have hn' : ¬epkNear (eaRay a d) a C B n := by
      intro hx
      obtain ⟨_,_,hl,hu⟩ := epj_index ha' hn'
      apply he
      apply eph_shadow ha' hY le_rfl hB _ _ hx
      · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hl
      exact hu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine hn ⟨hs.1,fun m hm => ?_⟩
    rcases lt_or_ge m B with hh|hh
    · exact hs.2 _ (mem_Ico.mpr ⟨hm,hh⟩)
    by_contra! ht
    apply hn'
    exact ⟨m,hh,(norm_le_pi_norm ((n+m) • eaRotation D a) ⟨d,hD'⟩).trans ht⟩
  refine ⟨Y,?_⟩
  filter_upwards [eventually_ge_atTop (a^(B+1)+L+1)] with G hG
  have hh : a^(B+1) < 2^G := lt_trans (by omega : a^(B+1) < G) Nat.lt_two_pow_self
  have hf (j : ℕ) (hj : ¬epkOk D G j) : e (j-G) := by
    obtain ⟨hj,hf⟩ := epk_failed hd hs' hm ha hD' hh hj
    obtain ⟨ht,ht'⟩ := epk_at ha' hj
    apply eph_shadow ha' hY _ hB ht _ hf
    · unfold C
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) a]
    rw [pow_add,mul_comm]
    exact ht'.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hl : L+1 ≤ 2^G := le_trans (by omega : L+1 ≤ G) Nat.lt_two_pow_self.le
  exact eph_watch_of_freq hk (J:=1+a*(W+1)) (by omega) hf
    (eph_freq hd ha' (by omega) hl (by unfold W; omega) hp hu hf) hv'

end EPHAlign

section EPHPick
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

variable {Y : epzPin} {w : epgWeight} {q : ℝ} {M N : ℕ}

def ephStart (D : Finset ℕ) (w : epgWeight) (q : ℝ) (G L R n a : ℕ) :=
  ∃ l m : ℕ, a+L ≤ l ∧ R*(l-a+m+L) ≤ 2^n ∧
    ∀ u ≥ l+m, epqStep D w q G G (u-l) u

lemma eph_pick (hH : 1 ≤ H) (hN : N ≤ H) (hL : L ≤ H) (hM : M ≤ H)
    (hr : 2 ≤ r) (hR : 8*R*H ≤ 2^n)
    (hc : ∀ X ≥ H,
      (2*r)*epjVisits (fun i => ¬epkOk D G i) X (a+N) ≤ X ∧
      (2*r)*epjVisits (epjGap (epjMark D G) J) X (a+N) ≤ X)
    (he : ∀ i m : ℕ, M ≤ m → epkOk D G i →
      r*epjVisits (epjGap (epjMark D G) J) m i ≤ m →
      epqStep D w q G G m (i+m)) :
    ephStart D w q G L R n a := by
  obtain ⟨l,hl,ho⟩ : ∃ l ∈ Ico (a+N+H) (a+N+2*H), epkOk D G l := by
    by_contra! h
    have hh : H ≤ epjVisits (fun i => ¬epkOk D G i) (2*H) (a+N) := by
      have hh' : H = (Ico (a+N+H) (a+N+2*H)).card := by rw [Nat.card_Ico]; omega
      exact hh'.le.trans (card_le_card (fun i hi => ea_mem.mpr ⟨mem_Ico.mpr
        ⟨by have := (mem_Ico.mp hi).1; omega,(mem_Ico.mp hi).2⟩,h i hi⟩))
    have hh' := (Nat.mul_le_mul_left (2*r) hh).trans (hc (2*H) (by omega)).1
    nlinarith
  obtain ⟨hl,hu⟩ := mem_Ico.mp hl
  refine ⟨l,2*H,by omega,?_,fun u hu' => ?_⟩
  · exact (Nat.mul_le_mul_left R (show l-a+2*H+L ≤ 8*H by omega)).trans
      ((by ring : R*(8*H)=8*R*H).le.trans hR)
  have he' : r*epjVisits (epjGap (epjMark D G) J) (u-l) l ≤ u-l := by
    have hh : epjVisits (epjGap (epjMark D G) J) (u-l) l ≤
        epjVisits (epjGap (epjMark D G) J) (2*(u-l)) (a+N) := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,h⟩ := ea_mem.mp hj
      obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
      exact ea_mem.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h⟩
    have := (Nat.mul_le_mul_left (2*r) hh).trans (hc (2*(u-l)) (by omega)).2
    rw [mul_assoc] at this
    omega
  simpa only [Nat.add_sub_of_le (by omega : l ≤ u)] using he l (u-l) (by omega) ho he'

lemma eph_start (hr : 2 ≤ r) (hR : 1 ≤ R) (hw : ephWatch D G (2*r) (16*R) Y)
    (h : ∀ J : ℕ, 1 ≤ J → ∃ M : ℕ, ∀ i m : ℕ, M ≤ m → epkOk D G i →
      r*epjVisits (epjGap (epjMark D G) J) m i ≤ m → epqStep D w q G G m (i+m))
    (L : ℕ) :
    ∀ᶠ n in atTop, ∀ a, Y.Safe a n → ephStart D w q G L R n a := by
  obtain ⟨J,N,hJ,hn⟩ := hw
  obtain ⟨M,hM⟩ := h J hJ
  filter_upwards [hn,eventually_ge_atTop ((N+M+L+1)*(8*R))] with n hn hn' a ha
  let H := 2^n/(8*R)
  have ht : N+M+L+1 ≤ H := (Nat.le_div_iff_mul_le (by omega)).mpr
    (hn'.trans Nat.lt_two_pow_self.le)
  apply eph_pick (H:=H) (N:=N) (by omega) (by omega) (by omega) (by omega) hr
    (Nat.mul_div_le _ _) _ hM
  intro X hx
  apply hn a X _ ha
  have he : 2^n < (H+1)*(8*R) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  exact he.le.trans ((Nat.mul_le_mul_right _ (by omega : H+1 ≤ 2*X)).trans (by ring_nf; omega))

end EPHPick

section EPHStep
open Finset Filter
open scoped Classical

variable {a d m n u v W V K Q J x y h i j B H G s b l t p r R L C : ℕ} {D : Finset ℕ} {δ : ℝ}

variable {M : epqBase} {W' : epqWeight M} {q : ℝ}

theorem eph_steps (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (ha : epqStrong M.B W'.p)
    (hq : 1 < q) (hR : 1 ≤ R) (L : ℕ) :
    ∃ Y : epzPin, ∀ᶠ G in atTop, ∀ᶠ n in atTop, ∀ a, Y.Safe a n →
        ephStart M.D W'.w q G L R n a := by
  obtain ⟨C,hC⟩ := W'.growth
  obtain ⟨K,hk⟩ := epj_control W'.regular W'.floor hC (W'.rate_gt ha)
  have he := W'.model hm hi hg
  have hl := eb_bad_lists M.min hs hk (ef_smooth hm he hs (ef_decay M he ha))
  obtain ⟨q',c,b,m,r,T,hq',hc,hb,he,hm',hr,hT,hc',hr',hT'⟩ := epj_tuning hk.one hq
  obtain ⟨Y,hY⟩ := eph_watch M.min hs hg (r:=2*(8*r)) (by omega) (16*R)
  refine ⟨Y,?_⟩
  filter_upwards [hY,eventually_ge_atTop 3] with G hY hG
  apply eph_start (by omega) hR hY _ L
  intro F hF
  let J := 2*(G+F+6)
  obtain ⟨α,hα⟩ := pow_unbounded_of_one_lt (K^J) (by norm_num : (1:ℝ) < 2)
  have hα' : K^J ≤ (2:ℝ)^(α+1) :=
    hα.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hs' : 1 ≤ (α+1)*2*T := Nat.succ_le_iff.mpr (by positivity)
  obtain ⟨P,Q,u,ζ,ε,U,hP,hu,hu',hv,hv'⟩ :=
    et_leaf_trials K (et_fine_all M.min) hl hG hq' hs' J m
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv'
  refine ⟨N+4*r*(Q+J)+1,fun i n hn ho hh => ?_⟩
  by_contra hf
  rw [he] at hf
  exact et_no_rich M.min hk hs' hP hu hu' (by omega : 0 < n) hv (hN n (by omega))
    (epj_bad_rich M.min hk hc hq' hm' hc' (le_refl J) hα' hb hr' hT' (by omega) ho hh hf)

end EPHStep

section EPHConv
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

noncomputable def ephConv (w : epgWeight) (E : Finset epLabel) (g : ℤ → ℝ) (x : ℤ) :=
  ∑ U ∈ E.powerset, w U * g (x - epWeight U)

lemma eph_nn (hw : epgRegular D w A) (E : Finset epLabel) (hg : ∀ t, 0 ≤ g t) (x : ℤ) :
    0 ≤ ephConv w E g x :=
  sum_nonneg fun U _ => mul_nonneg (hw.nonneg U) (hg _)

lemma eph_comm (w : epgWeight) (E F : Finset epLabel) (g : ℤ → ℝ) (x : ℤ) :
    ephConv w E (ephConv w F g) x = ephConv w F (ephConv w E g) x := by
  simp only [ephConv,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => by rw [sub_right_comm,mul_left_comm]

lemma eph_split (hw : epgRegular D w A) (hf : F ⊆ epgCut D i) (he : epgCut D i ⊆ E)
    (hg : ∀ t, 0 ≤ g t) (x : ℤ) :
    ephConv w (E \ F) g x ≤
      A*ephConv w (epgCut D i \ F) (ephConv w (E \ epgCut D i) g) x ∧
    ephConv w (epgCut D i \ F) (ephConv w (E \ epgCut D i) g) x ≤
      A*ephConv w (E \ F) g x := by
  let P := epgCut D i
  have hh : P \ F ⊆ E \ F := sdiff_subset_sdiff he (Subset.refl _)
  have heq : (E \ F) \ (P \ F) = E \ P := by
    apply Finset.ext
    intro z
    have hh : z ∈ F → z ∈ P := fun h => hf h
    constructor
    · intro hz
      obtain ⟨hz,h⟩ := mem_sdiff.mp hz
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨hz,fun hp => h (mem_sdiff.mpr ⟨hp,hz'⟩)⟩
    intro hz
    obtain ⟨hz,h⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz,fun h' => h (hh h')⟩,fun h' => h (mem_sdiff.mp h').1⟩
  let wf : epgWeight := fun U => w U*g (x-epWeight U)
  have hx : ephConv w (E \ F) g x =
      ∑ U ∈ (P \ F).powerset, ∑ V ∈ (E \ P).powerset, wf (U ∪ V) := by
    change epqMass wf (E \ F) = _
    rw [epq_expand hh,heq]
  have hwf (U : Finset epLabel) (hu : U ∈ (P \ F).powerset)
      (V : Finset epLabel) (hv : V ∈ (E \ P).powerset) :
      wf (U ∪ V) ≤ A*(w U*(w V*g (x-epWeight U-epWeight V))) ∧
      w U*(w V*g (x-epWeight U-epWeight V)) ≤ A*wf (U ∪ V) := by
    have hl := (mem_powerset.mp hu).trans sdiff_subset
    have hd : Disjoint V P := disjoint_left.mpr fun _ h => (mem_sdiff.mp ((mem_powerset.mp hv) h)).2
    unfold wf
    rw [epb_weight_union (hd.mono_right hl).symm,Nat.cast_add,←sub_sub]
    constructor
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hw.high i U V hl hd)
        (hg (x-epWeight U-epWeight V))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hw.low i U V hl hd)
      (hg (x-epWeight U-epWeight V))
  rw [hx]
  simp only [ephConv,mul_sum]
  exact ⟨sum_le_sum fun U hu => sum_le_sum fun V hv => (hwf U hu V hv).1,
    sum_le_sum fun U hu => sum_le_sum fun V hv => (hwf U hu V hv).2⟩

end EPHConv

section EPHRaw
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

def ephRaw (D : Finset ℕ) (w : epgWeight) (A : ℝ) (i : ℕ) (f : ℤ → ℝ) :=
  ∀ l ≥ i, ∀ u ≥ l, ∃ g : ℤ → ℝ, (∀ t, 0 ≤ g t) ∧ ∀ t,
    f t ≤ A^2 * ephConv w (epqShell D l u) g t ∧
    ephConv w (epqShell D l u) g t ≤ A^2 * f t

variable {M : epqBase} {W : epqWeight M}

lemma eph_profile (hm : M.valid) (hf : epfProfile M.B W.p i f) (hu : i ≤ u) :
    ∃ g : ℤ → ℝ, (∀ t, 0 ≤ g t) ∧ ∀ x, f x = ephConv W.w (M.G u \ M.G i) g x := by
  obtain ⟨g,hg,h⟩ := hf.2.2.2.2 u hu
  let V := W.vol (epfPlaces M.B i u)
  have hv : 0 < V := W.pos_vol _
  refine ⟨fun t => g t / V,fun t => div_nonneg (hg t) hv.le,fun x => ?_⟩
  have he := W.sum_dyadic hm i u (fun z => g (x - z))
  change (∑ S ∈ (M.G u \ M.G i).powerset, W.w S * g (x - epWeight S)) = V*_ at he
  rw [← h] at he
  simp only [ephConv,←mul_div_assoc,←sum_div,he]
  field_simp

lemma eph_raw (hm : M.valid) (hf : epfProfile M.B W.p i f) :
    ephRaw M.D W.w W.A (i+M.width) f := by
  intro l hl u hu
  have h₁ := (M.above i).trans (epg_cut_mono M.D hl)
  have h₂ := epg_cut_mono M.D hu
  obtain ⟨g,hg,he⟩ := eph_profile hm hf (by omega : i ≤ u)
  let H := ephConv W.w (M.G u \ epgCut M.D u) g
  have hh : ∀ t, 0 ≤ H t := eph_nn W.regular _ hg
  refine ⟨ephConv W.w (epgCut M.D l \ M.G i) H,eph_nn W.regular _ hh,fun t => ?_⟩
  obtain ⟨h₃,h₄⟩ := eph_split W.regular (h₁.trans h₂) (M.sub_G u) hg t
  obtain ⟨h₅,h₆⟩ := eph_split W.regular h₁ h₂ hh t
  rw [he,epqShell,eph_comm W.w _ _ H t,sq,mul_assoc,mul_assoc]
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_left h₅ W.regular.Apos.le),
    h₆.trans (mul_le_mul_of_nonneg_left h₄ W.regular.Apos.le)⟩

end EPHRaw

section EPHBall
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

def ephBall (j : ℕ) := Icc (-((2^j:ℕ):ℤ)) ((2^j:ℕ):ℤ)
def ephBox (E : Finset epLabel) (j : ℕ) :=
  Icc (-((2^j:ℕ):ℤ)) ((epWeight E:ℤ)+((2^j:ℕ):ℤ))
noncomputable def ephHit (E : Finset epLabel) (j : ℕ) (y : ℤ) :=
  E.powerset.filter fun S => (epWeight S:ℤ)-y ∈ ephBall j
noncomputable def ephF (w : epgWeight) (E : Finset epLabel) (j : ℕ) (y : ℤ) :=
  ∑ S ∈ ephHit E j y, w S

lemma eph_ball : x ∈ ephBall j ↔ x.natAbs ≤ 2^j := by
  rw [ephBall,mem_Icc]; omega

lemma eph_hit : U ∈ ephHit E j y ↔
    U ⊆ E ∧ (epWeight U:ℤ) ≤ y+((2^j:ℕ):ℤ) ∧ y ≤ (epWeight U:ℤ)+((2^j:ℕ):ℤ) := by
  rw [ephHit,mem_filter,mem_powerset,ephBall,mem_Icc]
  apply and_congr_right
  intro h; omega

lemma eph_sum_fiber (h : U ⊆ E) (j : ℕ) (g : ℤ → ℝ) (w : epgWeight) :
    ∑ t ∈ ephBall j, w U*g (t-epWeight U) =
      ∑ y ∈ ephBox E j, (if (epWeight U:ℤ)-y ∈ ephBall j then w U else 0)*g (-y) := by
  simp only [ite_mul,zero_mul,←sum_filter]
  refine sum_bij' (fun t _ => (epWeight U:ℤ)-t) (fun y _ => (epWeight U:ℤ)-y)
    (fun t ht => ?_) (fun y hy => (mem_filter.mp hy).2) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun _ _ => by congr 2; omega)
  rw [mem_filter,ephBox,mem_Icc,sub_sub_cancel]
  have hh := ep_weight_mono h
  have hh' := eph_ball.mp ht
  exact ⟨⟨by omega,by omega⟩,ht⟩

lemma eph_sum (E : Finset epLabel) (j : ℕ) (g : ℤ → ℝ) (w : epgWeight) :
    ∑ t ∈ ephBall j, ephConv w E g t = ∑ y ∈ ephBox E j, ephF w E j y*g (-y) := by
  simp only [ephConv,ephF,ephHit,sum_filter,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun U hu => eph_sum_fiber (mem_powerset.mp hu) _ _ _

lemma eph_mono_sum (hw : epgRegular D w A) (hg : ∀ t, 0 ≤ g t) (E : Finset epLabel)
    (v k : ℕ) :
    ∑ y ∈ ephBox E v, ephF w E k y*g (-y) ≤ ∑ t ∈ ephBall k, ephConv w E g t := by
  rw [eph_sum]
  rcases le_total v k with hv|hv
  · apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact fun y _ _ => mul_nonneg (sum_nonneg (fun _ _ => hw.nonneg _)) (hg _)
  apply le_of_eq
  symm
  apply sum_subset
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  intro y _ hy
  suffices hh : ephHit E k y = ∅ by simp [ephF,hh]
  apply eq_empty_of_forall_notMem
  intro S hs
  obtain ⟨hs,h₁,h₂⟩ := eph_hit.mp hs
  have hh := ep_weight_mono hs
  exact hy (mem_Icc.mpr ⟨by omega,by omega⟩)

end EPHBall

section EPHEdge
open Finset
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

lemma eph_flip (hw : epgRegular D w A) (hl : l ≤ u) (hs : U ⊆ epqShell D l u) :
    w U ≤ A^4 * w (epqShell D l u \ U) := by
  let V := epqShell D l u \ U
  have h₁ := hw.flip u U (hs.trans sdiff_subset)
  have he : epgCut D u \ U = epgCut D l ∪ V := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hz,hU⟩ := mem_sdiff.mp hz
      by_cases h : z ∈ epgCut D l
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz,h⟩,hU⟩)
    intro hz
    rcases mem_union.mp hz with h|h
    · exact mem_sdiff.mpr ⟨epg_cut_mono D hl h,fun hh => (mem_sdiff.mp (hs hh)).2 h⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  have hd : Disjoint V (epgCut D l) :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).2
  have h₂ := hw.high l (epgCut D l) V (Subset.refl _) hd
  have h₃ := hw.flip l (epgCut D l) (Subset.refl _)
  rw [sdiff_self] at h₃
  have h₄ := hw.low l ∅ ∅ (empty_subset _) (by simp)
  rw [empty_union] at h₄
  have h₅ := le_of_mul_le_mul_right h₄ (hw.pos _)
  have ha := hw.Apos
  have hv := hw.pos V
  rw [he] at h₁
  calc w U
    _ ≤ A*(A*(w (epgCut D l)*w V)) := h₁.trans (mul_le_mul_of_nonneg_left h₂ ha.le)
    _ ≤ A*(A*((A*A)*w V)) := by gcongr; exact h₃.trans (mul_le_mul_of_nonneg_left h₅ ha.le)
    _ = _ := by change _ = A^4*w V; ring

lemma eph_short (hd : ∀ d ∈ D, 3 ≤ d) (hs : U ⊆ epqShell D l u) (h : epWeight U < 2^v) :
    U ∈ (epqShell D l v).powerset := by
  apply mem_powerset.mpr
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hs hx)
  obtain ⟨ha,hb,_⟩ := (ep_mem hd).mp h₁
  have he : epValue x ≤ epWeight U :=
    single_le_sum (f:=epValue) (fun _ _ => Nat.zero_le _) hx
  exact mem_sdiff.mpr ⟨(ep_mem hd).mpr ⟨ha,hb,he.trans_lt h⟩,h₂⟩

lemma eph_right (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A) (hl : l ≤ u)
    (hy : (epWeight (epgCut D u):ℤ) < y+((2^v:ℕ):ℤ)) :
    ephF w (epqShell D l u) v y ≤ A^4*epqTotalMass D w l (v+1) := by
  let E := epqShell D l u
  let T := ephHit E v y
  let f (U : Finset epLabel) := E \ U
  have h (U : Finset epLabel) (hu : U ∈ T) : U ⊆ E := (eph_hit.mp hu).1
  have hn : Set.InjOn f (T:Set (Finset epLabel)) := by
    intro U hu V hv he
    exact (Finset.sdiff_sdiff_eq_self (h U hu)).symm.trans
      ((congrArg (fun Z => E \ Z) he).trans (Finset.sdiff_sdiff_eq_self (h V hv)))
  have ht : T.image f ⊆ (epqShell D l (v+1)).powerset := by
    intro Z hz
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,_,h₁⟩ := eph_hit.mp hu
    have h₂ : epWeight (E \ U) + epWeight U = epWeight E := sum_sdiff hs
    have h₃ := ep_weight_mono (show E ⊆ epgCut D u from sdiff_subset)
    exact eph_short hd (u:=u) (U:=E \ U) sdiff_subset (by rw [pow_succ]; omega)
  calc ephF w E v y
    _ ≤ ∑ U ∈ T, A^4*w (f U) := sum_le_sum fun U hu => eph_flip hw hl (h U hu)
    _ = A^4 * ∑ Z ∈ T.image f, w Z := by rw [sum_image hn,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => hw.nonneg _)) (by positivity)

end EPHEdge

section EPHTax
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

lemma eph_pay (hw : epqGrowth D w b K) (hb : 1 < b) (hl : l ≤ v)
    (G : ℕ) :
    epqTotalMass D w l (v+1)*(2*b)^G ≤
      K^2*(2*b)*epqTotalMass D w l (v+G) := by
  have hc := zero_lt_one.trans_le hw.1
  have h₁ := (hw.2 l (v+1) (by omega)).2
  have h₂ := (hw.2 l (v+G) (by omega)).1
  calc
    _ ≤ K*(2*b)^(v+1-l)*(2*b)^G := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = K*(2*b)*(2*b)^(v+G-l) := by
      rw [mul_assoc,←pow_add,mul_assoc K (2*b),←pow_succ',show v+1-l+G=v+G-l+1 by omega]
    _ ≤ K*(2*b)*(K*epqTotalMass D w l (v+G)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

noncomputable def ephTax (A K b : ℝ) (G : ℕ) := A^4*K^2*(2*b)/(2*b)^G

lemma eph_edge (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hg : epqGrowth D w b K) (hb : 1 < b) (hl : l ≤ v)
    (hy : ¬epkInterior D G (v+G) y) :
    ephF w (epqShell D l (v+G)) v y ≤
      ephTax A K b G * epqTotalMass D w l (v+G) := by
  have ha := hw.Apos
  have hh : ephF w (epqShell D l (v+G)) v y ≤ A^4*epqTotalMass D w l (v+1) := by
    rw [epkInterior,epkCentral,epk_power_trim (by omega : G ≤ v+G),Nat.add_sub_cancel] at hy
    by_cases hr : (epWeight (epgCut D (v+G)):ℤ) < y+((2^v:ℕ):ℤ)
    · exact eph_right hd hw (by omega) hr
    have hc : y < ((2^v:ℕ):ℤ) := by omega
    apply le_trans _ (le_mul_of_one_le_left (epq_mass_positive hw l (v+1)).le (one_le_pow₀ hw.one))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hw.nonneg _)
    intro U hu
    obtain ⟨hu,hh,_⟩ := eph_hit.mp hu
    exact eph_short hd hu (by rw [pow_succ]; omega)
  apply hh.trans
  rw [ephTax,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (eph_pay hg hb hl G) (by positivity : 0 ≤ A^4)
  linarith only [he]

lemma eph_box_bound (hd : ∀ d ∈ D, 3 ≤ d) (hH : 1+2*D.card ≤ 2^H)
    (h : E ⊆ epgCut D u) (hv : v ≤ u) :
    2^v + epWeight E ≤ 2^(u+H) := by
  have h₁ := (ep_weight_mono h).trans (epg_cut_up hd u)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  rw [add_comm u,pow_add]
  exact le_trans (by nlinarith : 2^v+epWeight E ≤ (1+2*D.card)*2^u)
    (Nat.mul_le_mul_right _ hH)

lemma eph_wide (hd : ∀ d ∈ D, 3 ≤ d) (hH : 1+2*D.card ≤ 2^H)
    (h : E ⊆ epgCut D u) (hv : v ≤ u) (hy : y ∈ ephBox E v) :
    ephF w E (u+H) y = epqMass w E := by
  suffices he : ephHit E (u+H) y = E.powerset by rw [ephF,he]; rfl
  apply Subset.antisymm (filter_subset _ _)
  intro U hu
  have hu' := mem_powerset.mp hu
  have he := eph_box_bound hd hH h hv
  have ht := ep_weight_mono hu'
  obtain ⟨hy,hy'⟩ := mem_Icc.mp hy
  exact eph_hit.mpr ⟨hu',by omega,by omega⟩

end EPHTax

section EPHHit
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

lemma eph_total_upper (hw : epgRegular D w A) (v : ℕ) (y : ℤ) (E : Finset epLabel) :
    ephF w E v y ≤ epqMass w E :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw.nonneg _)

lemma eph_hits (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A) (hq : 1 < q)
    (hH : 1+2*D.card ≤ 2^H) (hl : l ≤ u) (hs : epqStep D w q G G (u-l) u)
    (hy : epkInterior D G u y) :
    epqTotalMass D w l u ≤ (2*q)^(u-l)*ephF w (epqShell D l u) (l+H) y := by
  have he := hs.2 y hy
  rw [Nat.sub_sub_self hl] at he
  apply (epq_success_weight hw he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hw.nonneg _)
  intro U hu
  obtain ⟨hu,h₁,h₂⟩ := mem_filter.mp hu
  have hh := eph_box_bound hd hH (Subset.refl (epgCut D l)) le_rfl
  have := Nat.zero_le ((2:ℕ)^l)
  have := Nat.zero_le ((2:ℕ)^(l+H))
  exact eph_hit.mpr ⟨mem_powerset.mp hu,by omega,by omega⟩

lemma eph_fiber (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hg : epqGrowth D w b K) (hb : 1 < b) (hq : 1 < q)
    (hH : 1+2*D.card ≤ 2^H) (hl : l ≤ v)
    (hs : epqStep D w q G G (v+G-l) (v+G))
    (hy : y ∈ ephBox (epqShell D l (v+G)) v) :
    ephF w (epqShell D l (v+G)) v y ≤
      (2*q)^(v+G-l)*ephF w (epqShell D l (v+G)) (l+H) y +
      ephTax A K b G*ephF w (epqShell D l (v+G)) (v+G+H) y := by
  have ha := hw.Apos
  have hc := zero_lt_one.trans_le hg.1
  rw [eph_wide (E:=epqShell D l (v+G)) hd hH (u:=v+G) sdiff_subset (by omega) hy]
  by_cases he : epkInterior D G (v+G) y
  · have hb' : 0 ≤ ephTax A K b G := by unfold ephTax; positivity
    apply le_add_of_le_of_nonneg _ (mul_nonneg hb' (epq_mass_positive hw l (v+G)).le)
    exact (eph_total_upper hw v y _).trans (eph_hits hd hw hq hH (by omega) hs he)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => hw.nonneg _)))
    (eph_edge hd hw hg hb hl he)

noncomputable def ephSum (f : ℤ → ℝ) (v : ℕ) := ∑ x ∈ ephBall v, f x

lemma eph_convolved (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hK : epqGrowth D w b K) (hb : 1 < b) (hq : 1 < q)
    (hH : 1+2*D.card ≤ 2^H) (hl : l ≤ v)
    (hs : epqStep D w q G G (v+G-l) (v+G)) (hg : ∀ t, 0 ≤ g t) :
    let F := ephConv w (epqShell D l (v+G)) g
    ephSum F v ≤ (2*q)^(v+G-l)*ephSum F (l+H) + ephTax A K b G*ephSum F (v+G+H) := by
  let E := epqShell D l (v+G)
  have he := eph_mono_sum hw hg E v
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (he (l+H)) (by positivity))
    (mul_le_mul_of_nonneg_left (he (v+G+H)) (by unfold ephTax; positivity)))
  rw [ephSum,eph_sum,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun y hy => by
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right
      (eph_fiber hd hw hK hb hq hH hl hs hy) (hg (-y))

end EPHHit

section EPHScale
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

noncomputable def ephScale (f : ℤ → ℝ) (q : ℝ) (v : ℕ) := ephSum f v/(2*q)^v

lemma eph_scale_eq (f : ℤ → ℝ) (hq : 1 < q) (v : ℕ) :
    ephSum f v = (2*q)^v * ephScale f q v := by
  rw [ephScale,mul_div_cancel₀ _ (by positivity)]

lemma eph_nonneg (hf : ∀ t, 0 ≤ f t) (hq : 1 < q) (v : ℕ) : 0 ≤ ephScale f q v :=
  div_nonneg (sum_nonneg (fun _ _ => hf _)) (by positivity)

lemma eph_bdd (hf : ∀ (m : ℕ) (s : ℤ), s.natAbs < 2^m → f s ≤ K * q^m)
    (hq : 1 < q) : ∃ Z : ℝ, ∀ v, ephScale f q v ≤ Z := by
  refine ⟨3*(|K| *q),fun v => ?_⟩
  have hh : (ephBall v).card ≤ 3*2^v := by
    rw [ephBall,Int.card_Icc]
    have := Nat.two_pow_pos v
    omega
  have hc : ((ephBall v).card:ℝ) ≤ 3*2^v := by exact_mod_cast hh
  rw [ephScale,div_le_iff₀ (by positivity)]
  calc ephSum f v
    _ ≤ ∑ _ ∈ ephBall v, |K| * q^(v+1) := sum_le_sum fun t ht =>
      (hf (v+1) t ((eph_ball.mp ht).trans_lt (Nat.pow_lt_pow_right (by decide)
        (Nat.lt_succ_self _)))).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    _ = ((ephBall v).card:ℝ) * (|K| * q^(v+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3*2^v)*(|K| * q^(v+1)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_succ,mul_pow]; ring

lemma eph_absorb {F : ℕ → ℝ} (hb : ∃ Z : ℝ, ∀ v, F v ≤ Z)
    (h : ∀ v ≥ l, F v ≤ c + (1/2)*F (v+s)) (hv : l ≤ v) : F v ≤ 2*c := by
  obtain ⟨Z,hZ⟩ := hb
  by_contra! hh
  have he (n : ℕ) : (2:ℝ)^n*(F v-2*c) ≤ F (v+n*s)-2*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,add_mul,one_mul,←add_assoc]
      linarith only [ih,h (v+n*s) (by omega)]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((Z-2*c)/(F v-2*c)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith only [hm,he m,hZ (v+m*s)]

noncomputable def ephCost (A q : ℝ) (G H : ℕ) := A^4*(2*q)^(G+H)

lemma eph_discount (A K : ℝ) (hq : 1 < q) (hqb : q < b) (H : ℕ) :
    ∀ᶠ G in atTop, ephCost A q G H * ephTax A K b G ≤ 1/2 := by
  let C := A^4*(2*q)^H*(A^4*K^2*(2*b))
  have hb : 1 < b := hq.trans hqb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (2*q)/(2*b)) ((div_lt_one (by positivity)).mpr (by linarith))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with G hG
  rw [div_pow] at hG
  rw [ephCost,ephTax,pow_add]
  unfold C at hG
  exact le_trans (by ring_nf; exact le_rfl) hG

end EPHScale

section EPHIter
open Finset Filter
open scoped Classical

variable {E F T U V : Finset epLabel} {w : epgWeight} {A K q c b r : ℝ} {D : Finset ℕ}
    {l i j u v n m s G H : ℕ} {f g : ℤ → ℝ} {x y t : ℤ}

lemma eph_sum_le (h : ∀ t, f t ≤ A*g t) (v : ℕ) :
    ephSum f v ≤ A*ephSum g v := by
  rw [ephSum,ephSum,mul_sum]
  exact sum_le_sum fun t _ => h t

lemma eph_recur (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hK : epqGrowth D w b K) (hb : 1 < b) (hq : 1 < q)
    (hH : 1+2*D.card ≤ 2^H) (hf : ∀ t, 0 ≤ f t) (hraw : ephRaw D w A i f)
    (hi : i ≤ l) (hl : l ≤ v) (hs : epqStep D w q G G (v+G-l) (v+G))
    (hG : ephCost A q G H * ephTax A K b G ≤ 1/2) :
    ephScale f q v ≤ ephCost A q G H*ephScale f q (l+H) + (1/2)*ephScale f q (v+G+H) := by
  obtain ⟨g,hg,h⟩ := hraw l hi (v+G) (by omega)
  let F := ephConv w (epqShell D l (v+G)) g
  let L := ephTax A K b G
  have hh (j : ℕ) : ephSum F j ≤ A^2*ephSum f j := eph_sum_le (fun t => (h t).2) j
  have hL : 0 ≤ L := by unfold L ephTax; positivity
  have he : ephSum f v ≤ A^4*((2*q)^(v+G-l)*ephSum f (l+H) + L*ephSum f (v+G+H)) := calc
    _ ≤ A^2 * ephSum F v := eph_sum_le (fun t => (h t).1) _
    _ ≤ A^2 *((2*q)^(v+G-l)*ephSum F (l+H) + L*ephSum F (v+G+H)) :=
      mul_le_mul_of_nonneg_left (eph_convolved hd hw hK hb hq hH hl hs hg) (sq_nonneg _)
    _ ≤ A^2 *((2*q)^(v+G-l)*(A^2*ephSum f (l+H)) + L*(A^2*ephSum f (v+G+H))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hh _) (by positivity))
        (mul_le_mul_of_nonneg_left (hh _) hL)) (sq_nonneg _)
    _ = _ := by ring
  rw [eph_scale_eq f hq v,eph_scale_eq f hq (l+H),eph_scale_eq f hq (v+G+H),
    ←mul_assoc ((2*q)^(v+G-l)),←pow_add,show v+G-l+(l+H)=v+G+H by omega,
    (add_assoc) v G H,pow_add _ v] at he
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hG (eph_nonneg hf hq _)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*q)^v)
  exact he.trans_eq (by rw [add_assoc v G H,ephCost]; unfold L; ring)

lemma eph_iter (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hK : epqGrowth D w b K) (hb : 1 < b) (hq : 1 < q)
    (hH : 1+2*D.card ≤ 2^H) (hf : ∀ t, 0 ≤ f t) (hraw : ephRaw D w A i f)
    (hbnd : ∃ Z : ℝ, ∀ v, ephScale f q v ≤ Z)
    (hi : i ≤ l) (hs : ∀ u ≥ l+m, epqStep D w q G G (u-l) u)
    (hG : ephCost A q G H * ephTax A K b G ≤ 1/2) :
    ∀ v ≥ l+m, ephScale f q v ≤ 2*ephCost A q G H*ephScale f q (l+H) := by
  intro v hv
  rw [mul_assoc]
  apply eph_absorb (s:=G+H) hbnd _ hv
  intro u hu
  rw [←add_assoc u]
  exact eph_recur hd hw hK hb hq hH hf hraw hi (by omega) (hs _ (by omega)) hG

end EPHIter

section EPHInside
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

lemma eph_inside (hj : j+6 ≤ m) (x : epfG m) (hx : x.valMinAbs ∈ ephBall j) :
    1/(2^40*2^j:ℝ) ≤ (epfRootLaw (2^(m-(j+6))) (2^m)).w x := by
  apply le_trans _ (epf_mean_bounds hj x).1
  let U := (2:ℝ)^(j+6)
  have he : epfLen x ≤ U :=
    le_trans (by unfold epfLen; exact_mod_cast eph_ball.mp hx : epfLen x ≤ 2^j)
      (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _))
  have hu : 0 < U := by unfold U; positivity
  have hh := epf_len_nonneg x
  rw [epf_env_eq (by positivity)]
  calc
    _ = (1/2^30)*(U^3/(2*U)^4) := by unfold U; rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by change 0 < (U+epfLen x)^4; positivity)
      (pow_le_pow_left₀ (by change 0 ≤ U+epfLen x; positivity) (by linarith) 4))
        (by positivity)

lemma eph_lower (hf : ∀ t, 0 ≤ f t) (hj : j+6 ≤ m) :
    ephSum f j ≤ 2^40*2^j*epfSm f j m := by
  have hh (t : ℤ) (ht : t ∈ ephBall j) : (t : epfG m).valMinAbs = t := by
    apply epf_lift_int
    have he := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j+1 < m)
    rw [pow_succ'] at he
    exact (Nat.mul_le_mul_left 2 (eph_ball.mp ht)).trans_lt he
  rw [epfSm,ite_eq_left hj]
  let r := epfRootLaw (2^(m-(j+6))) (2^m)
  let F (x : epfG m) := r.w x*f x.valMinAbs
  have hi : Set.InjOn (fun t : ℤ => (t : epfG m)) (ephBall j : Set ℤ) :=
    fun t ht s hs he => (hh t ht).symm.trans
      ((congrArg ZMod.valMinAbs he).trans (hh s hs))
  have he : ∑ t ∈ ephBall j, F t ≤ ∑ x, F x := by
    have ht := sum_le_sum_of_subset_of_nonneg
      (subset_univ ((ephBall j).image (fun t : ℤ => (t : epfG m))))
      (f:=F) (fun x _ _ => mul_nonneg (r.nn x) (hf _))
    rwa [sum_image hi] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^40*2^j))
  rw [ephSum,mul_sum]
  apply sum_le_sum
  intro t ht
  have hl := eph_inside hj (t : epfG m) (by rwa [hh t ht])
  have hv := (div_le_iff₀ (by positivity)).mp hl
  change f t ≤ _*(r.w _*f _)
  rw [hh t ht,←mul_assoc]
  exact le_mul_of_one_le_left (hf _) (by rwa [mul_comm])

end EPHInside

section EPHOutside
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

lemma eph_cover (x : epfG m) (j : ℕ) :
    ∃ d ∈ range (m+1), x.valMinAbs ∈ ephBall (j+d) ∧
      (2:ℝ)^(j+d) ≤ 2*(2^(j+6)+epfLen x) := by
  let P (d : ℕ) := x.valMinAbs ∈ ephBall (j+d)
  have he : P m := by
    apply eph_ball.mpr
    exact (ZMod.natAbs_valMinAbs_le x).trans ((Nat.div_le_self _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  have ht : ∃ d, P d := ⟨m,he⟩
  let d := Nat.find ht
  have hd : d ≤ m := Nat.find_min' ht he
  refine ⟨d,mem_range.mpr (by omega),Nat.find_spec ht,?_⟩
  have hh := epf_len_nonneg x
  by_cases hz : d = 0
  · rw [hz,add_zero]
    have := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (by omega : j ≤ j+6)
    linarith [show (0:ℝ) ≤ 2^j by positivity]
  have hp : ¬P (d-1) := Nat.find_min ht (by change d-1 < d; omega)
  have hu : (2:ℝ)^(j+(d-1)) < epfLen x := by
    unfold epfLen
    exact_mod_cast not_le.mp (fun h => hp (eph_ball.mpr h))
  rw [show j+d=j+(d-1)+1 by omega,pow_succ]
  linarith only [hu,show (0:ℝ) ≤ 2^(j+6) by positivity]

lemma eph_outer (hj : j+6 ≤ m) (x : epfG m)
    (hx : (2:ℝ)^(j+d) ≤ 2*(2^(j+6)+epfLen x)) :
    (epfRootLaw (2^(m-(j+6))) (2^m)).w x ≤
      (2:ℝ)^54/(2^j*16^d) := by
  apply (epf_mean_bounds hj x).2.trans
  rw [epf_env_eq (by positivity)]
  have he := epf_len_nonneg x
  have h : (0:ℝ) < 2^(j+d)/2 := by positivity
  calc
    _ ≤ 2^32 * (((2:ℝ)^(j+6))^3/(2^(j+d)/2)^4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h.le (by linarith) 4)) (by positivity)
    _ = _ := by
      rw [pow_add,pow_add,show (16:ℝ) = 2^4 by norm_num,← pow_mul,mul_comm 4 d,pow_mul]
      field_simp

lemma eph_major (hj : j+6 ≤ m) (x : epfG m) :
    (epfRootLaw (2^(m-(j+6))) (2^m)).w x ≤
      ∑ d ∈ range (m+1),
        if x.valMinAbs ∈ ephBall (j+d) then (2:ℝ)^54/(2^j*16^d) else 0 := by
  obtain ⟨d,hd,hx,he⟩ := eph_cover x j
  apply le_trans _ (single_le_sum (f:=fun d =>
    if x.valMinAbs ∈ ephBall (j+d) then (2:ℝ)^54/(2^j*16^d) else 0)
      (fun _ _ => by split_ifs <;> positivity) hd)
  rw [ite_eq_left hx]
  exact eph_outer hj x he

end EPHOutside

section EPHUpper
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

lemma eph_lift_sum (hf : ∀ t, 0 ≤ f t) (m j : ℕ) :
    ∑ x : epfG m, (if x.valMinAbs ∈ ephBall j then f x.valMinAbs else 0) ≤ ephSum f j := by
  let T := univ.filter (fun x : epfG m => x.valMinAbs ∈ ephBall j)
  have he : T.image ZMod.valMinAbs ⊆ ephBall j := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have hh : Set.InjOn ZMod.valMinAbs (T:Set (epfG m)) := by
    intro x _ y _ h
    simpa using congrArg (fun z : ℤ => (z : epfG m)) h
  rw [←sum_filter]
  exact (sum_image (f:=f) hh).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg he (fun x _ _ => hf x))

lemma eph_layer_upper (hf : ∀ t, 0 ≤ f t) (hj : j+6 ≤ m) :
    epfSm f j m ≤ ∑ d ∈ range (m+1), (2:ℝ)^54/(2^j*16^d)*ephSum f (j+d) := by
  rw [epfSm,ite_eq_left hj,epfMean,epLaw.E]
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (eph_major hj x)
    (hf x.valMinAbs))
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  apply le_trans _ (mul_le_mul_of_nonneg_left (eph_lift_sum hf m (j+d))
    (by positivity : 0 ≤ (2:ℝ)^54/(2^j*16^d)))
  rw [mul_sum]
  exact sum_le_sum fun x _ => by split_ifs <;> simp

lemma eph_upper (hf : ∀ t, 0 ≤ f t) (hj : j+6 ≤ m) (hq : 1 < q) (hq' : q < 2)
    (hh : ∀ v ≥ j, ephScale f q v ≤ C) :
    epfSm f j m ≤ 2^55*q^j*C := by
  have hc := (eph_nonneg hf hq j).trans (hh _ le_rfl)
  have hr : 0 < q/8 := by positivity
  have hr' : q/8 < 1 := by linarith
  have h := epz_geom hr hr' (m+1)
  have h₂ : 1/(1-q/8) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine (eph_layer_upper hf hj).trans ?_
  apply le_trans (b:=(2:ℝ)^54*q^j*C*∑ d ∈ range (m+1), (q/8)^d)
  · rw [mul_sum]
    apply sum_le_sum
    intro d _
    rw [eph_scale_eq f hq (j+d)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hh (j+d) (by omega)) (by positivity : 0 ≤ (2*q)^(j+d)))
      (by positivity : 0 ≤ (2:ℝ)^54/(2^j*16^d)))
    rw [pow_add,mul_pow,mul_pow,div_pow,show (16:ℝ) = 2*8 by norm_num,mul_pow]
    exact le_of_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left (h.trans h₂) (by positivity)).trans_eq (by ring)

end EPHUpper

section EPHLimit
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

structure ephLimit (f : ℤ → ℝ) (A : ℕ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ f t
  means : epfMeans A
  along : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, Tendsto (fun n => epfSm f j (φ n)) atTop (𝓝 (A j))

lemma ephLimit.low (h : ephLimit f A) (hq : 1 < q) (j : ℕ) :
    q^j*ephScale f q j ≤ 2^40*A j := by
  obtain ⟨φ,hφ,ht⟩ := h.along
  have he : ephSum f j ≤ 2^40*2^j*A j := by
    apply ge_of_tendsto ((ht j).const_mul _)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (j+6))] with n hn
    exact eph_lower h.nn hn
  rw [eph_scale_eq f hq j,mul_pow, mul_assoc, mul_comm ((2:ℝ)^40),mul_assoc] at he
  exact le_of_mul_le_mul_left he (by positivity)

lemma ephLimit.high (h : ephLimit f A) (hq : 1 < q) (hq' : q < 2)
    (hh : ∀ v ≥ j, ephScale f q v ≤ C) :
    A j ≤ 2^55*q^j*C := by
  obtain ⟨φ,hφ,ht⟩ := h.along
  apply le_of_tendsto (ht j)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (j+6))] with n hn
  exact eph_upper h.nn hn hq hq' hh

lemma ephLimit.gain (h : ephLimit f A) (hq : 1 < q) (hq' : q < 2) (hc : 0 < C)
    (hh : ∀ v ≥ j, ephScale f q v ≤ C*ephScale f q l) :
    Real.log (A j) ≤ Real.log (A l) + Real.log (2^95*C) +
      ((j:ℝ) - l)*Real.log q := by
  have h₁ := h.high hq hq' hh
  have h₂ := h.low hq l
  have h₃ : A j*q^l ≤ A l*(2^95*C)*q^j := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ q^l),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2^55*C*q^j)]
  have hj := h.means.pos j
  have hl := h.means.pos l
  have he := Real.log_le_log (by positivity) h₃
  rw [Real.log_mul hj.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul hl.ne' (by positivity),Real.log_pow,Real.log_pow] at he
  linarith only [he]

lemma ephLimit.mass (h : ephLimit f A) (hq : 1 < q) (hq' : q < 2) (hc : 0 < C)
    (hl : a ≤ l) (hh : ∀ v ≥ l+m, ephScale f q v ≤ C*ephScale f q (l+H)) :
    epnMass A a (a+2^n) ≤ 65*((l-a+m+H:ℕ):ℝ) + |Real.log (2^95*C)| + 2^n*Real.log q := by
  have ha := h.means
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup' (s:=range (a+2^n+1)) (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) A
  have he : epnLog A (a+2^n) = Real.log (A j) := congrArg _ hj'
  have hq₀ := Real.log_pos hq
  have hp := abs_nonneg (Real.log (2^95*C))
  by_cases hu : j ≤ l+m+H
  · have hh' : epnMass A a (a+2^n) ≤ epnMass A a (l+m+H) := by
      rw [epnMass,he,epnMass]
      exact sub_le_sub (Real.log_le_log (ha.pos j) (epf_max_ge A hu)) le_rfl
    apply (hh'.trans (epn_linear ha _ _)).trans
    rw [show l+m+H-a=l-a+m+H by omega]
    exact le_trans (le_add_of_nonneg_right hp) (le_add_of_nonneg_right (by positivity))
  have hg := h.gain (l:=l+H) (j:=j) hq hq' hc (fun v hv => hh v (by omega))
  have hl' : Real.log (A (l+H)) ≤ epnLog A (l+H) :=
    Real.log_le_log (ha.pos _) (epf_max_ge A le_rfl)
  have hj' : (j:ℝ)-(l+H:ℕ) ≤ 2^n := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j ≤ 2^n + (l+H) by have := mem_range.mp hj; omega)
  have h₁ := epn_linear ha a (l+H)
  have h₂ : ((l+H-a:ℕ):ℝ) ≤ (l-a+m+H:ℕ) := by exact_mod_cast (show l+H-a ≤ l-a+m+H by omega)
  rw [epnMass] at h₁
  rw [epnMass,he]
  linarith only [hg,hl',h₁,h₂,mul_le_mul_of_nonneg_right hj' hq₀.le,
    le_abs_self (Real.log (2^95*C))]

end EPHLimit

section EPHInitial
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

lemma eph_small (hz : 0 < Z) (hr : 195 ≤ Z*R) (hq : Real.log q ≤ Z/3)
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, R*b ≤ 2^n →
      65*b + |Real.log (2^95*C)| + 2^n*Real.log q ≤ Z*2^n := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (3 * |Real.log (2^95*C)| / Z)
    (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with n hn b hb
  have hh := (div_lt_iff₀ hz).mp (hN.trans_le (pow_le_pow_right₀ one_le_two hn))
  have hb' : (R:ℝ)*b ≤ 2^n := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_left hb' hz.le
  have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) b)
  have h₃ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2:ℝ)^n)
  linarith only [hh,h₁,h₂,h₃]

variable {M : epqBase} {W : epqWeight M}

theorem eph_initial (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (ha : epqStrong M.B W.p)
    (hf : epfProfile M.B W.p i f) (hl : ephLimit f A) : epzInitial A := by
  intro Z hz
  obtain ⟨R,hR⟩ := exists_nat_gt (195/Z)
  have hr := (div_lt_iff₀' hz).mp hR
  have hr' : 1 ≤ R := Nat.succ_le_iff.mpr (by exact_mod_cast
    (show (0:ℝ) < R from lt_trans (by positivity) hR))
  have hb := W.rate_gt ha
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min (lt_min hb one_lt_two)
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < Z/3)))
  rw [lt_min_iff,lt_min_iff] at hq'
  have ht := (Real.log_lt_iff_lt_exp (by positivity)).mpr hq'.2
  obtain ⟨K,hK⟩ := W.growth
  let L := i+M.width+(1+2*M.D.card)
  have hL : 1+2*M.D.card ≤ 2^L := le_trans (Nat.le_add_left _ _) Nat.lt_two_pow_self.le
  obtain ⟨Y,hY⟩ := eph_steps hs hg hm hi ha hq hr' L
  obtain ⟨G,hG,hY⟩ := ((eph_discount W.A K hq hq'.1.1 L).and hY).exists
  obtain ⟨C,hC⟩ := hf.2.2.2.1 q hq
  have h₀ := eph_bdd hC hq
  have hc : 0 < 2*ephCost W.A q G L := by
    have := W.regular.Apos
    unfold ephCost
    positivity
  refine ⟨Y,?_⟩
  filter_upwards [hY,eph_small hz hr.le ht.le (2*ephCost W.A q G L)] with n hy hn a hy'
  obtain ⟨l,m,hl',hr'',he⟩ := hy a hy'
  have h₁ := eph_iter M.min W.regular hK hb hq hL hf.1 (eph_raw hm hf) h₀
    (by unfold L at hl'; omega : i+M.width ≤ l) he hG
  exact (hl.mass hq hq'.1.2 hc (by omega : a ≤ l) h₁).trans (hn _ hr'')

end EPHInitial

section EPHTrials
open Finset Filter
open scoped Classical

open Topology
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a d v l m n i j R H G L : ℕ}
    {f : ℤ → ℝ} {q Z C : ℝ} {A : ℕ → ℝ} {φ : ℕ → ℕ}

lemma eph_trials (hb : epfModel B p) (hf : epfProfile B p i f) (hl : ephLimit f A) :
    epfTrials B p i A := by
  obtain ⟨φ,hφ,ht⟩ := hl.along
  have ha := hl.means
  intro N hN ε hε L
  obtain ⟨g,hg,h⟩ := hf.2.2.2.2 N hN
  have hh (j : ℕ) : Tendsto (fun n => epfMean j (epfWrap B p g N (φ n) i)) atTop (𝓝 (A j)) := by
    have h' := (epf_wrap_limit hb hf hg h j).comp hφ.tendsto_atTop
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using h'.add (ht j)
  have he : ∀ᶠ n in atTop, ∀ j ∈ range (N+1),
      |epfMean j (epfWrap B p g N (φ n) i) - A j| ≤ ε * A j := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendsto_nhds.mp (hh j) (ε * A j) (mul_pos hε (ha.pos j))]
      with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  obtain ⟨n,hl,hm,hn⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop L)).and
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (4*(∑ b ∈ B,b)*2^N))).and he)).exists
  exact ⟨φ n,hl,epfWrap B p g N (φ n),
    epf_wrap_cyclic hb hf.2.1 hg h (hm.trans_lt Nat.lt_two_pow_self),
    fun j hj => hn j (mem_range.mpr (by omega))⟩

theorem eph_positive {M : epqBase} {W : epqWeight M} {τ : ℝ}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1)
    (hm : M.valid) (hi : M.independent) (hd : d=6 ∨ d=7) (he : M.B = {81,4,d})
    (hh : epfTriple M.B W.p d τ)
    (hc : ∀ i A, epfMeans A → epfTrials M.B W.p i A → epfTripChain M.B i A d) :
    epqPositive M.B W.p := by
  intro i f hf
  have hb := W.model hm hi hg
  have hw := epq_strong_triple hb hh
  obtain ⟨A,φ,ha,hφ,ht⟩ := epf_sm_compact hf
  have h : ephLimit f A := ⟨hf.1,ha,φ,hφ,ht⟩
  exact epz_trip hb hd he ha (hc i A ha (eph_trials hb hf h)) (eph_initial hs hg hm hi hw hf h)

end EPHTrials

section EPGDenseAPI
open Finset Filter
open scoped Classical

noncomputable def epgWidth (u v : ℕ) := ((v-u:ℕ):ℝ)*Real.log 2

noncomputable def epgMaskRow (V : ℕ → ℝ → ℝ) (b n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, -Real.log (V b ((b:ℝ)^j*x))

noncomputable def epgCost (p : ℕ → ℕ → ℝ) (τ : ℝ) (u v b : ℕ) (x : ℝ) :=
  epfRow b (p b) τ (epfQIdx b v-epfQIdx b u) (epfQ b u*x)

noncomputable def epgPower (b : ℕ) : ℝ :=
  if b = 6 ∨ b = 7 then epfOrder b - (0.001:ℝ) else epfOrder b

noncomputable def epgScalar (c : Fin 12 → ℕ) (x : Fin 12 → ℝ) :=
  ∑ j, (c j:ℝ) * x j

noncomputable def epgTemplate (B : Finset ℕ) (u v : ℕ) (x : Fin 12 → ℝ)
    (b : B) (j : Fin 12) : ℤ :=
  ⌊(2:ℝ)^(v-u)*Int.fract ((epfQ b u:ℝ)*x j)⌋

def epgHash (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, 0 < M → ∀ w : Fin 12 → ℕ,
    ∃ c : Fin 12 → ℕ, (∀ j, 0 < c j ∧ c j % M = w j % M) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u v : ℕ, u ≤ v → ∀ S : Finset (Fin 12 → ℝ),
      epfSpan u (S.image (epgScalar c)) →
      Set.InjOn (fun x => (epgTemplate B u v x,⌊(2:ℝ)^v*epgScalar c x⌋)) ↑S →
      ∑ x ∈ S, Real.exp (-(∑ j, ∑ b ∈ B, epgPower b * epgCost p τ u v b (x j))) ≤
        Real.exp (C + ε * epgWidth u v)

def epgGood (p : ℕ → ℕ → ℝ) (τ δ : ℝ) (X Y Z : ℕ → ℝ) (L b : ℕ) (x : ℝ) : Prop :=
  let W := (L:ℝ) * Real.log b
  |epfRow b (p b) τ L x - X b * W| ≤ δ * W ∧
  |epgMaskRow epfVM b L x - Y b * W| ≤ δ * W ∧
  |epgMaskRow epfVA b L x - Z b * W| ≤ δ * W

def epgWordRegular (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ δ : ℝ) (X Y Z : ℕ → ℝ)
    (L u v : ℕ) (x : ℝ) : Prop :=
  ∀ b ∈ B, ((range (epfDepth L b u v)).filter fun k =>
    ¬ epgGood p τ δ X Y Z L b ((b:ℝ)^(L*k) * ((epfQ b u:ℝ) * x))).card ≤
    δ * epfDepth L b u v + (1:ℝ)

def epgActive (B : Finset ℕ) (X Y Z : ℕ → ℝ) (ε h : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ 1 ∧ (0 < h →
    21*h ≤ 24*(∑ b ∈ B, X b) - (∑ b ∈ B, Y b) - 21*((∑ b ∈ B, epfLow b)-1) + ε ∧
    21*h ≤ 24*(∑ b ∈ B, X b) - (∑ b ∈ B, Z b) - 21*((∑ b ∈ B, epfLowA b)-1) + ε ∧
    h ≤ 1 - (∑ b ∈ B, epfBeta b) + (∑ b ∈ B, Y b) + ε ∧
    h ≤ 1 - (∑ b ∈ B, epfBetaA b) + (∑ b ∈ B, Z b) + ε)

def epgDense (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : Fin 12 → ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 1 ≤ C ∧
      ∀ X Y Z : ℕ → ℝ, (∀ b ∈ B, 0 ≤ X b) →
      ∃ h : ℝ, epgActive B X Y Z ε h ∧
      ∀ u v : ℕ, u ≤ v → ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
        ((∀ x ∈ S, epgWordRegular B p τ δ X Y Z L u v x) →
          (S.card:ℝ) ≤ Real.exp (C + (h+ε) * epgWidth u v)) ∧
        ((∀ x ∈ S, ∃ y : Fin 12 → ℝ, epgScalar c y = x ∧
            ∀ j, epgWordRegular B p τ δ X Y Z L u v (y j)) →
          (S.card:ℝ) ≤ Real.exp (C + (12*5.6*(X 81+X 4)+ε) * epgWidth u v))

end EPGDenseAPI

section EPGLiftAPI
open Finset
open scoped Classical

abbrev epgLiftDigit (aux : Bool) (b : ℕ) := (Fin 12 → Fin b) × epgMaskDigit aux b

noncomputable def epgLiftProb (p : ℕ → ℕ → ℝ) {aux : Bool} {b : ℕ}
    (z : epgLiftDigit aux b) : ℝ :=
  (∏ j, p b (z.1 j).val) * epgMaskProb z.2

abbrev epgLiftWord (aux : Bool) (B : Finset ℕ) (n : B → ℕ) :=
  ∀ b : B, Fin (n b) → epgLiftDigit aux b.val

noncomputable def epgLiftMass (p : ℕ → ℕ → ℝ) {aux : Bool} {B : Finset ℕ} {n : B → ℕ}
    (x : epgLiftWord aux B n) : ℝ :=
  ∏ b, ∏ i, epgLiftProb p (x b i)

def epgLiftNum {aux : Bool} {b n : ℕ} (x : Fin n → epgLiftDigit aux b) (j : Fin 12) : ℕ :=
  epNatRay b (fun i => (x i).1 j)

def epgLiftIndex (s : Fin 12 → ℤ) {aux : Bool} {b n : ℕ} (x : Fin n → epgLiftDigit aux b) : ℤ :=
  (∑ j, s j * epgLiftNum x j) + ∑ i, (b:ℤ)^i.val * epgMaskValue (x i).2

noncomputable def epgDelta (aux : Bool) (d : ℕ) : ℝ :=
  if aux then (if d = 6 then 1.98645 else 1.98339)
  else (if d = 6 then 2.84773 else 2.78088)

def epgLift (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ (aux : Bool) (s : Fin 12 → ℤ), (∀ j, |s j| = 1) →
  ∀ ε K : ℝ, 0 < ε → 1 ≤ K → ∃ C : ℝ, 1 ≤ C ∧
  ∀ L : ℝ, 0 ≤ L → ∀ n : B → ℕ, (∀ b : B, |n b * Real.log b.val - L| ≤ K) →
  ∀ q : B → ℝ, (∀ b, K⁻¹ ≤ |q b| ∧ |q b| ≤ K) →
  ∀ S : Finset (epgLiftWord aux B n),
  (∀ x ∈ S, ∀ y ∈ S, ∀ j, |∑ b, q b * ((epgLiftNum (x b) j:ℝ) - epgLiftNum (y b) j)| ≤ K) →
  (∀ x ∈ S, ∀ y ∈ S, ∀ b : B, (aux = false ∨ b.val ≠ d) →
    epgLiftIndex s (x b) = epgLiftIndex s (y b)) →
  ∑ x ∈ S, epgLiftMass p x ≤ Real.exp (C - (12+epgDelta aux d-ε)*L)

end EPGLiftAPI

section EPGDensePower
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y ε : ℝ}

lemma epg_power_bounds (b : ℕ) :
    5 ≤ epgPower b ∧ (epfOrder b:ℝ) ≤ epgPower b + 0.001 := by
  unfold epgPower epfOrder
  split_ifs <;> norm_num

lemma epg_high_nonneg (b : ℕ) : 0 ≤ 1 - epfHigh b := by
  unfold epfHigh epfSel
  split_ifs <;> norm_num

lemma epg_cylinder_pow {p : ℕ → ℝ} (ht : 0 < τ) (hb : 1 ≤ b^L)
    {Z : ℕ → ℝ} (hz : ∀ a < b^L, 0 ≤ Z a ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∏ k ∈ range L, (epfFloor b p τ ((a+x)/(b:ℝ)^L * (b:ℝ)^k))^n ≤ Z a)
    (x : ℝ) :
    Real.exp (-(n:ℝ)*epfRow b p τ L x) ≤ Z (epfFirst (b^L) hb x).val := by
  obtain ⟨z,h₁,h₂,he⟩ := epf_first_repr hb x
  push_cast at he
  refine le_trans (le_of_eq ?_) ((hz _ (epfFirst (b^L) hb x).isLt).2 z h₁ h₂)
  rw [neg_mul,← mul_neg,Real.exp_nat_mul,epf_row_exp ht,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [he,mul_comm (x-_),mul_sub,← Nat.cast_pow,← Int.cast_natCast,← Int.cast_mul,epf_floor_period]

lemma epg_power_interpolate (b : ℕ) (h : 0 ≤ x) {W : ℝ} (_hw : 0 ≤ W) :
    Real.exp (-epgPower b * x) ≤
      Real.exp (0.0002 * W) * Real.exp (-(epfOrder b:ℝ) * x) + Real.exp (-W) := by
  rcases le_total x (0.2 * W) with hh|hh
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hh,mul_le_mul_of_nonneg_right (epg_power_bounds b).2 h]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [Real.exp_le_exp]
    linarith only [hh,mul_le_mul_of_nonneg_right (epg_power_bounds b).1 h]

structure epgPowerGrid (b : ℕ) (p : ℕ → ℝ) (τ : ℝ) (L : ℕ) (W : Fin (b^L) → ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  unit : ∀ i, W i ≤ 1
  mass : ∑ i, W i ≤ Real.exp ((1-epfHigh b+0.0005) * Real.log (↑(b^L:ℕ)))
  major : ∀ (hb : 1 ≤ b^L) (x : ℝ),
    Real.exp (-epgPower b * epfRow b p τ L x) ≤ W (epfFirst (b^L) hb x)

lemma epg_power_mass (hb : 1 < b) (hL : 5000 ≤ L)
    {Z : ℕ → ℝ} (hz : ∑ i ∈ range (b^L), Z i ≤ (b:ℝ)^((1-epfHigh b+0.0001)*L))
    {W : Fin (b^L) → ℝ} (hw : ∀ i, W i ≤
      Real.exp (0.0002 * (L*Real.log b)) * Z i + Real.exp (-(L*Real.log b))) :
    ∑ i, W i ≤ Real.exp ((1-epfHigh b+0.0005) * Real.log (↑(b^L:ℕ))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => hw i)).trans ?_
  rw [sum_add_distrib,← mul_sum,Fin.sum_univ_eq_sum_range,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Real.log_pow]
  have hi : (b:ℝ)^L * Real.exp (-(L*Real.log b)) = 1 := by
    rw [← Real.log_pow,Real.exp_neg,Real.exp_log (by positivity),mul_inv_cancel₀ (by positivity)]
  rw [hi]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) 1).trans ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < (b:ℝ)),← Real.exp_add]
  set z := 0.0002 * ((L:ℝ)*Real.log b) + Real.log b * ((1-epfHigh b+0.0001)*L)
  have hz' : 0 ≤ z := by have := epg_high_nonneg b; unfold z; positivity
  have hh : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz'
  have hg : Real.log 2 ≤ 0.0002 * (L*Real.log b) := by
    have hl : (5000:ℝ) ≤ L := by exact_mod_cast hL
    have hk := Real.log_le_log zero_lt_two (by exact_mod_cast hb : (2:ℝ) ≤ b)
    linarith only [hk,mul_le_mul_of_nonneg_right hl (ep_log_pos hb).le]
  refine (add_le_add_right hh _).trans ?_
  rw [← two_mul,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add,Real.exp_le_exp]
  unfold z
  linarith only [hg]

end EPGDensePower

section EPGDenseGrid
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L : ℕ} {τ x y ε : ℝ}

lemma epg_power_eventual (hb : epfModel B p) (ht : epfTriple B p d τ) (h : b ∈ B) :
    ∀ᶠ L : ℕ in atTop, ∃ W, epgPowerGrid b (p b) τ L W := by
  obtain ⟨N,hN⟩ := ht.high b h 0.0001 (by norm_num)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 5000] with L hL hL'
  obtain ⟨Z,hz,hm⟩ := hN L hL
  let W : Fin (b^L) → ℝ := fun i =>
    min 1 (Real.exp (0.0002 * (L*Real.log b)) * Z i + Real.exp (-(L*Real.log b)))
  have h₀ (i : Fin (b^L)) : 0 ≤ W i :=
    le_min zero_le_one (add_nonneg (mul_nonneg (Real.exp_pos _).le (hz _ i.isLt).1)
      (Real.exp_pos _).le)
  refine ⟨W,h₀,fun i => min_le_left _ _,epg_power_mass (hb.radix _ h) hL' hm
    (fun i => min_le_right _ _),?_⟩
  intro hrad x
  have hh := epf_row_nn hb h ht.floor_pos ht.floor_lt.le L x
  apply le_min
  · rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ((by norm_num : (0:ℝ) ≤ 5).trans (epg_power_bounds b).1)) hh
  · exact (epg_power_interpolate b hh
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg b))).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (epg_cylinder_pow ht.floor_pos hrad hz x) (Real.exp_pos _).le) _)

noncomputable def epgRank (b : ℕ) := 12*(1-epfHigh b+0.0005)

lemma epg_rank_high (b : ℕ) : epgRank b ≤ 1 := by
  unfold epgRank epfHigh epfSel
  split_ifs <;> norm_num

lemma epg_rank_total (ht : epfTriple B p d τ) :
    (∑ i : B, epgRank i.val) + 1 ≤ Fintype.card B := by
  rw [Fintype.card_coe,sum_coe_sort B epgRank,ht.radices]
  rcases ht.last with rfl|rfl <;> norm_num [epgRank,epfHigh,epfSel]

lemma epg_power_grid (hb : epfModel B p) (ht : epfTriple B p d τ) :
    ∃ (L : ℕ) (W : epfTables B L), 1 ≤ L ∧
      ∀ i : B, epgPowerGrid i.val (p i) τ L (W i) := by
  have hh : ∀ᶠ L : ℕ in atTop, ∀ i : B, ∃ W, epgPowerGrid i.val (p i) τ L W :=
    eventually_all.mpr fun i => epg_power_eventual hb ht i.property
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop 1).and hh).exists
  choose W hw using h
  exact ⟨L,W,hL,hw⟩

lemma epg_hash_grid (hb : epfModel B p) (ht : epfTriple B p d τ) (he : 0 < ε)
    {W : epfTables B L} (hL : 1 ≤ L)
    (hw : ∀ i : B, epgPowerGrid i.val (p i) τ L (W i)) (M : ℕ) (hM : 0 < M)
    (v : Fin 12 → ℕ) :
    ∃ c : Fin 12 → ℕ, (∀ j, 0 < c j ∧ c j % M = v j % M) ∧
      epLineBound (epfRad B L) (fun _ => epRPValue c) (fun i => {epRPWeight (W i)}) ε := by
  refine epRP_line (epf_rad_indep hb hL) (fun i j => ⟨(hw i).nn j,(hw i).unit j⟩)
    ?_ (epg_rank_total ht) he M hM v
  intro i
  refine ⟨epg_rank_high _,?_⟩
  refine (pow_le_pow_left₀ (sum_nonneg fun z _ => (hw i).nn z) (hw i).mass 12).trans ?_
  rw [← Real.exp_nat_mul,epgRank,epfRad]
  norm_num [mul_assoc]

end EPGDenseGrid

section EPGDenseCombine
open Finset
open scoped Classical
variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v : ℕ} {τ x y ε : ℝ}

abbrev epgCoeff := Fin 12 → ℕ

noncomputable def epgSize (c : epgCoeff) := (∑ j, (c j:ℝ))

lemma epg_abs_sum (c : epgCoeff) {x : Fin 12 → ℝ} (h : ∀ j, |x j| ≤ 1) :
    |∑ j, (c j:ℝ)*x j| ≤ epgSize c := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h i)

lemma epgSize_nn (c : epgCoeff) : 0 ≤ epgSize c :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

noncomputable def epgStart (c : epgCoeff) (u b : ℕ) (x : Fin 12 → ℝ) : ℤ :=
  ∑ j, (c j:ℤ)*⌊(epfQ b u:ℝ)*x j⌋

lemma epg_start_err (c : epgCoeff) (u b : ℕ) (x : Fin 12 → ℝ) :
    |(epfQ b u:ℝ)*epgScalar c x - epgStart c u b x| ≤ epgSize c := by
  have hh (j : Fin 12) : |Int.fract ((epfQ b u:ℝ)*x j)| ≤ 1 :=
    (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le
  refine le_trans (le_of_eq ?_) (epg_abs_sum c hh)
  congr 1
  simp only [epgScalar,epgStart,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    mul_sum,← sum_sub_distrib,Int.fract]
  exact sum_congr rfl fun _ _ => by ring

noncomputable def epgCode (hb : epfModel B p) (L u v : ℕ) (x : Fin 12 → ℝ) :
    epASWord (fun i : B => Fin 12 → epfAlphabet B L i) (epfDepths B L u v) :=
  fun i k j => epfCode hb L u v (x j) i k

lemma epg_combination (c : epgCoeff) (b : ℕ) (x : Fin n → Fin 12 → Fin b) :
    epScalarVal b (epRPValue c) x = ∑ j, (c j:ℝ) *
      epScalarVal b (fun z : Fin b => (z.val:ℝ)) (fun k => x k j) := by
  simp only [epScalarVal,epRPValue,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma epg_code_err (hb : epfModel B p) (c : epgCoeff) (L u v : ℕ) (i : B)
    (x : Fin 12 → ℝ) :
    |epScalarVal (epfRad B L i) (epRPValue c) (epgCode hb L u v x i) -
      (epfRad B L i:ℝ)^(epfDepths B L u v i) *
        ((epfQ i u:ℝ) * epgScalar c x - epgStart c u i x)| ≤ epgSize c := by
  let f (j : Fin 12) := epScalarVal (epfRad B L i) (fun z : epfAlphabet B L i => (z.val:ℝ))
    (epfCode hb L u v (x j) i)
  let A := (epfRad B L i:ℝ)^(epfDepths B L u v i)
  have hh (j : Fin 12) : |f j - A*Int.fract ((epfQ i u:ℝ)*x j)| ≤ 1 :=
    (epf_read_err (epf_pow_radix (hb.radix _ i.property) _) _ _).le
  refine le_trans (le_of_eq ?_) (epg_abs_sum c hh)
  congr 1
  rw [epg_combination]
  simp only [epgScalar,epgStart,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,
    ← sum_sub_distrib,Int.fract]
  apply sum_congr rfl
  intro j _
  change (c j:ℝ)*f j - A*_ = (c j:ℝ)*(f j - A*_)
  ring

end EPGDenseCombine
