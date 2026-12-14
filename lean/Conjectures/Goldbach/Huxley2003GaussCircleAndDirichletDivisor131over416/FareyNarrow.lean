import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyPacket

/-!
Small-radius and low-frequency branches for the target N^(12/37).
The four-derivative estimate handles the narrow cone at a ≤ N^(163/370).
The complementary Q=1 branch needs only nN ≤ a N^(24/37).
-/

/- ArcNeedle2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def ruler (N : ℕ) := (N:ℝ)^((1:ℝ)/370)
def markV (N : ℕ) := (ruler N)^120

theorem ruler_props {N : ℕ} (hN : 2≤ N) :
    1≤ ruler N ∧ 1≤ U N ∧ U N≤ markV N ∧
    (ruler N)^370=N ∧ (ruler N)^185=Real.sqrt N ∧
    (ruler N)^148 ≤ (N:ℝ)^((167:ℝ)/416) ∧
    U N ≤ (ruler N)^117 ∧ markV N=(N:ℝ)^((12:ℝ)/37) := by
  have hx : (0:ℝ)< N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold markV ruler U
  refine ⟨Real.one_le_rpow h1 (by norm_num),Real.one_le_rpow h1 (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le]; norm_num
  · rw [←Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow];norm_num
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];norm_num

set_option maxRecDepth 3000 in
theorem narrow_limits {a R T Q : ℝ} (ht : 1≤ T) (hq : 1≤ Q) (hqt : Q≤ T^5)
    (ha : T^148≤ a) (ha' : a≤ T^163) (har : R*a=T^240*Q^2) :
    Q^4≤ R ∧ a*Q^14≤ R^3 ∧ R*Q^8≤ a := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  have hr : T^77≤ R := by
    apply le_of_mul_le_mul_right _ ha0
    rw [har]
    calc
      _ ≤ T^77*T^163 := by gcongr
      _ = T^240 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
  refine ⟨(pow_le_pow_left₀ hq0.le hqt 4).trans
    ((show (T^5)^4≤ T^77 by rw [←pow_mul];exact pow_le_pow_right₀ ht (by decide)).trans hr),?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0< a^3)
    calc
      _ = a^4*Q^8*Q^6 := by ring
      _ ≤ (T^163)^4*(T^5)^8*Q^6 := by gcongr
      _ = T^692*Q^6 := by ring
      _ ≤ T^720*Q^6 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide)) (by positivity)
      _ = (T^240*Q^2)^3 := by ring
      _ = _ := by rw [←har,mul_pow]
  · apply le_of_mul_le_mul_right _ ha0
    calc
      _ = R*a*Q^8 := by ring
      _ = T^240*Q^10 := by rw [har];ring
      _ ≤ T^240*(T^5)^10 := by gcongr
      _ = T^290 := by ring
      _ ≤ T^296 := pow_le_pow_right₀ ht (by decide)
      _ = T^148*T^148 := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 500000 in
theorem narrow_root_front {l r : ℕ} {w T R a Q : ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hw : 0 ≤ w)
    (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) (hR : 16 ≤ R)
    (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^5)
    (ha : T^148 ≤ a) (ha' : a ≤ T^163) (har : R*a = T^240*Q^2) :
    ‖∑ p ∈ Icc l r, e (2*a*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      1000000000*R/Q := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  have hr0 : 0< R := by linarith
  have hr : (r:ℝ) ≤ 2*R := by linarith
  obtain ⟨h4,hu,hd⟩ := narrow_limits ht hq hqt ha ha' har
  change ‖oscFront (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r‖ ≤ _
  refine osc_order (k:=2) (f:=fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) (Q:=Q) (R:=R) (L:=a/(32*R^3)) hl hlr hr hR hq h4 (by positivity) ?_ ?_
    (sqrt_jet4 hl hw ha0 hr0 h1 h2)
  · change a/(32*R^3)*Q^14 ≤ 1
    field_simp
    linarith only [hu,show 0 ≤ R^3 by positivity]
  · change (Q^4)^2 ≤ _
    field_simp
    linarith only [hd]
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcNeedleDual2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem needle_prefix {a b : ℕ} {A w R T Q : ℝ} {S : Finset ℕ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^5)
    (ha : T^148 ≤ (a:ℝ))
    (har : Q=1 ∨ ((a:ℝ)≤ T^163 ∧ R*a = T^240*Q^2))
    (hs : S ⊆ arch a b A w R) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k, i ≤ k → k ≤ j → k ∈ S) :
    ‖∑ p ∈ S, e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤ 1000000000*R/Q := by
  have hr0 : 0< R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,norm_zero];positivity
  let l := S.min' hne
  let r := S.max' hne
  have hl : l ∈ S := S.min'_mem _
  have hr : r ∈ S := S.max'_mem _
  have h1 := (arch_mem.mp (hs hl)).1
  have h2 := (arch_mem.mp (hs hr)).1
  have hlr : l ≤ r := S.min'_le r hr
  have he : S = Icc l r := by
    ext k
    exact ⟨fun hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩,
      fun hk => hc l hl r hr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2⟩
  rw [he]
  rcases har with h|h
  · rw [h,div_one]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    have h3 : r+1-l ≤ ⌊2*R⌋₊ := by
      have := h1.1.1
      have := h2.1.2
      omega
    exact ((Nat.cast_le.mpr h3).trans (Nat.floor_le (by positivity))).trans (by linarith)
  exact narrow_root_front h1.1.1 hlr hw h1.2.1 h2.2.2 hR ht hq hqt ha h.1 h.2

theorem needle_weighted {a b : ℕ} {A w R T Q : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^5)
    (ha : T^148 ≤ (a:ℝ)) (hb : b ≤ 2*a) (hA : 0 < A)
    (har : Q=1 ∨ ((a:ℝ)≤ T^163 ∧ R*a = T^240*Q^2)) :
    ‖∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
      e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      (4*Real.sqrt (a/R))*(1000000000*R/Q) := by
  have hr0 : 0 < R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  let S := arch a b A w R
  let f := fun p : ℕ => e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))
  have h0 : ‖∑ p ∈ S, f p‖ ≤ 1000000000*R/Q :=
    needle_prefix hw hR ht hq hqt ha har (Subset.refl S)
      (fun _ hi _ hj _ => arch_interval hA hw hi hj)
  have h1 (v : ℕ) : ‖∑ p ∈ front S v, f p‖ ≤ 1000000000*R/Q := by
    refine needle_prefix hw hR ht hq hqt ha har (filter_subset _ _) ?_
    intro i hi j hj k hik hkj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨arch_interval hA hw (mem_filter.mp hi).1 hj hik hkj,hkj.trans_lt hj'⟩
  refine weighted_front f (by positivity) S h0 h1 (localWidth A w)
    (4*Real.sqrt (a/R)) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨⟨_,hi1,_⟩,_,hi2⟩ := arch_mem.mp hi
    have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
    refine ⟨Real.sqrt_nonneg _,?_⟩
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (div_le_div₀ (by positivity) (hi2.trans hb') (by positivity) hi1).trans_eq (by field_simp;ring)
  intro i hi j _ hij
  exact (turn_anti hA hw (arch_mem.mp hi).1.1.1 hij).2


set_option maxRecDepth 3000 in
theorem needle_dual {a b : ℕ} {A w R T G : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hg : 0 ≤ G)
    (ha : T^148 ≤ (a:ℝ)) (hb : b ≤ 2*a)
    (hA : A = R*(a:ℝ)^2) (har : R*a ≤ T^250) (hsmall : (a:ℝ)≤ T^163 ∨ R*a≤ T^240) :
    ‖dualAction a b A w G R‖ ≤ 16000000000*T^120 := by
  have hr0 : 0 < R := by linarith
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  have hA0 : 0 < A := by rw [hA];positivity
  let Q := max 1 (Real.sqrt (R*a)/T^120)
  have hq : 1 ≤ Q := le_max_left _ _
  have hq0 := zero_lt_one.trans_le hq
  have hqt : Q ≤ T^5 := by
    refine max_le (one_le_pow₀ ht) ?_
    rw [div_le_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,har.trans_eq (by ring)⟩
  have he : Q=1 ∨ ((a:ℝ)≤ T^163 ∧ R*a = T^240*Q^2) := by
    rcases le_total (Real.sqrt (R*a)/T^120) 1 with h|h
    · exact Or.inl (max_eq_left h)
    rcases hsmall with hsmall|hsmall
    swap
    · left
      exact max_eq_left ((div_le_one (by positivity : 0< T^120)).mpr
        (Real.sqrt_le_iff.mpr ⟨by positivity,hsmall.trans_eq (by ring)⟩))
    right
    refine ⟨hsmall,?_⟩
    unfold Q
    rw [max_eq_right h,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have he' : Real.sqrt (a/R)*R ≤ Q*T^120 := by
    have hx : Real.sqrt (a/R)*R = Real.sqrt (R*a) := by
      calc
        _ = Real.sqrt (a/R)*Real.sqrt (R^2) := by rw [Real.sqrt_sq hr0.le]
        _ = _ := by rw [← Real.sqrt_mul (by positivity)];congr 1;field_simp
    rw [hx]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hs : dualAction a b A w G R =
      (∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
        e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))) * fresnel G := by
    unfold dualAction rootTerm arch
    rw [←sum_filter,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hx : Real.sqrt (A*(p+w)) = Real.sqrt R*(a:ℝ)*Real.sqrt (p+w) := by
      rw [Real.sqrt_mul hA0.le,hA,Real.sqrt_mul hr0.le,Real.sqrt_sq ha0.le]
    rw [stationaryWave,hx,show 2*(Real.sqrt R*a*Real.sqrt (p+w)) =
      2*(a:ℝ)*Real.sqrt R*Real.sqrt (p+w) by ring]
    ring
  rw [hs,norm_mul]
  refine (mul_le_mul (needle_weighted hw hR ht hq hqt ha hb hA0 he)
    (fresnel_norm hg) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 16000000000*(Real.sqrt (a/R)*R)/Q := by ring
    _ ≤ 16000000000*(Q*T^120)/Q := by gcongr
    _ = _ := by field_simp
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ArcNeedleFreq -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

set_option maxRecDepth 3000 in
theorem needle_rootAction (s : Sector) {N a b n : ℕ} {w : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hn' : (n:ℝ) ≤ a/markV N)
    (hsmall : (a:ℝ)≤(ruler N)^163 ∨ (n:ℝ)*N≤ a*(ruler N)^240) (hw : 0 ≤ w) :
    ‖rootAction s N a b n w‖ ≤ 16000000000*markV N := by
  obtain ⟨ht,hu,hv,h370,_,h148,_⟩ := ruler_props hN
  have hv0 : 0< markV N := zero_lt_one.trans_le (hu.trans hv)
  obtain ⟨_,_,_,_,_,_,hl⟩ := raw_parameters s hN ha hab hcap hn
  have ha0 : (0:ℝ)< a := by positivity
  have hval : amper s N n = rate s N n a*(a:ℝ)^2 :=
    (div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne').symm
  have hlim : rate s N n a * a ≤ (ruler N)^250 := by
    apply le_of_mul_le_mul_right _ ha0
    apply le_of_mul_le_mul_right _ hv0
    calc
      _ = amper s N n * markV N := by rw [hval];ring
      _ ≤ n*(N:ℝ)*markV N := mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (den_bounds s).1) hv0.le
      _ = n*markV N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hv0).mp hn') (by positivity)
      _ = _ := by unfold markV;rw [←h370];ring
  unfold rootAction
  split
  next hr =>
    refine needle_dual hw hr ht (Real.sqrt_nonneg _) (h148.trans hl.le) hb hval hlim ?_
    rcases hsmall with h|h
    · exact Or.inl h
    right
    apply le_of_mul_le_mul_right _ ha0
    calc
      _ = amper s N n := by rw [hval];ring
      _ ≤ n*(N:ℝ) := div_le_self (by positivity) (den_bounds s).1
      _ ≤ _ := h.trans_eq (by ring)
  rw [norm_zero];positivity

set_option maxRecDepth 3000 in
theorem needle_freq (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ a/markV N)
    (hsmall : (a:ℝ)≤(ruler N)^163 ∨ (n:ℝ)*N≤ a*(ruler N)^240) :
    ‖freq (segment s a b) (arg s N) n‖ ≤ 65000000000*markV N := by
  obtain ⟨_,hu,hv,_⟩ := ruler_props hN
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := hu0.trans_le hv
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hua : U N ≤ a := hv.trans ((one_le_div hv0).mp (hn1.trans hn'))
  by_cases h : inside s N a n
  swap
  · exact (safe_sector s hN ha hab hb hcap hn hua h).trans (by linarith only [hv,hu])
  have hk : n ≤ cut N a := Nat.le_floor (hn'.trans
    (div_le_div_of_nonneg_left (by positivity) hu0 hv))
  have hnL := mem_live.mpr ⟨⟨hn,hk⟩,h⟩
  have he := freq_root_error s hN (by omega) hab hb hcap hnL
  have hs : ‖rootFreq s N a b n‖ ≤ 4*(16000000000*markV N) := by
    rw [rootFreq_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, 16000000000*markV N := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rootTwist_le s n j)).trans
          (needle_rootAction s hN (by omega) hab hb hcap hnL hn' hsmall (by unfold grid;positivity))
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat]
  exact (norm_le_norm_sub_add _ (rootFreq s N a b n)).trans
    ((add_le_add he hs).trans (by linarith only [hv,hu]))
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
