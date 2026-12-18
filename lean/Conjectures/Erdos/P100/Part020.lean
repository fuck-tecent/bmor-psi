import Conjectures.Erdos.P100.Part019

namespace Diameter100.Klein
open scoped Classical
open MotionIncidence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def esPointDegree (B : Finset Label) (p : OMA.Space) : ℕ :=
  (B.filter fun r => (OMA.esLine r.1 r.2).Contains p).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ESAffineThreeRich : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset OMA.Space) (B : Finset Label) (N k : ℕ),
    ESAffinePlaneBound B N → 3 ≤ k →
    ((P.filter fun p => k ≤ esPointDegree B p).card:ℝ) ≤ C*(
      (B.card:ℝ)^(3/2:ℝ)/(k:ℝ)^2+((B.card:ℝ)*N)/(k:ℝ)^3+(B.card:ℝ)/k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esPointDegree_sum (B : Finset Label) (P : Finset OMA.Space) :
    (∑ p ∈ P, (esPointDegree B p:ℝ)) =
      ∑ r ∈ B, ((P.filter fun p => (OMA.esLine r.1 r.2).Contains p).card:ℝ) := by
  simp_rw [esPointDegree,← Finset.sum_boole]
  exact Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_sqrt_term {p C b : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hb : 0 < b) :
    p*Real.sqrt ((10*C*b^(3/2:ℝ))/p) = Real.sqrt (10*C)*p^(1/2:ℝ)*b^(3/4:ℝ) := by
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ 10*C),
    Real.sqrt_eq_rpow (x:=b^(3/2:ℝ)),← Real.rpow_mul hb.le]
  rw [show (3/2:ℝ)*(1/2:ℝ) = 3/4 by norm_num]
  rw [← Real.sqrt_eq_rpow]
  have h := Real.sq_sqrt hp.le
  have hp' : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have he : p/Real.sqrt p = Real.sqrt p := (div_eq_iff hp'.ne').mpr
    (by simpa only [pow_two] using h.symm)
  calc
    _ = (p/Real.sqrt p)*(Real.sqrt (10*C)*b^(3/4:ℝ)) := by ring
    _ = _ := by rw [he]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_cube_term {p T : ℝ} (hp : 0 < p) (hT : 0 ≤ T) :
    p*(T/p)^(1/3:ℝ) = p^(2/3:ℝ)*T^(1/3:ℝ) := by
  rw [Real.div_rpow hT hp.le]
  have he : p/p^(1/3:ℝ) = p^(2/3:ℝ) := by
    calc
      _ = p^(1:ℝ)/p^(1/3:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hp]; norm_num
  rw [← he]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_incidence_of_three_rich (h : ESAffineThreeRich) : ESAffineIncidence := by
  obtain ⟨C,hC,hrich⟩ := h
  let C' := 24+2*Real.sqrt (10*C)+2*C^(1/3:ℝ)
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  refine ⟨C',hC',?_⟩
  intro P B N hplane
  rcases B.eq_empty_or_nonempty with hB|hB
  · simp only [hB,Finset.sum_empty,Finset.card_empty,Nat.cast_zero]
    positivity
  rcases P.eq_empty_or_nonempty with hP|hP
  · simp only [hP,Finset.filter_empty,Finset.card_empty,Nat.cast_zero,Finset.sum_const_zero]
    positivity
  let p : ℝ := P.card
  let b : ℝ := B.card
  have hp : 0 < p := Nat.cast_pos.mpr hP.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr hB.card_pos
  have hb₁ : 1 ≤ b := by dsimp only [b]; exact_mod_cast hB.card_pos
  have hbs : 1 ≤ Real.sqrt b := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb₁
  let M := ⌈8*Real.sqrt b⌉₊
  have hM : 8*Real.sqrt b ≤ (M:ℝ) := Nat.le_ceil _
  have hM₈ : 8 ≤ (M:ℝ) := by linarith only [hM,hbs]
  have hMlo : Real.sqrt b ≤ (M:ℝ) := by linarith only [hM,hbs]
  have hMhi : (M:ℝ) ≤ 9*Real.sqrt b := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ 8*Real.sqrt b by positivity)
    change (M:ℝ) < 8*Real.sqrt b+1 at hm
    linarith only [hm,hbs]
  let Q := P.filter fun z => M ≤ esPointDegree B z
  let f := fun z => min M (esPointDegree B z)
  have hsplit : (∑ z ∈ P, (esPointDegree B z:ℝ)) ≤
      (∑ z ∈ P, (f z:ℝ))+(∑ z ∈ Q, (esPointDegree B z:ℝ)) := by
    dsimp only [Q]
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : M ≤ esPointDegree B z
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_left (Nat.cast_nonneg (f z))
    · rw [ite_eq_right h,add_zero]
      simpa only [f,min_eq_right (le_of_not_ge h)] using le_rfl (a := (esPointDegree B z:ℝ))
  let A := 10*C*b^(3/2:ℝ)
  let T := C*b*(N:ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have htail (k : ℕ) (hk : 3 ≤ k) : ((P.filter fun z => k ≤ f z).card:ℝ) ≤ A/(k:ℝ)^2+T/(k:ℝ)^3 := by
    by_cases h : k ≤ M
    · have hcast : (k:ℝ) ≤ 9*Real.sqrt b := (Nat.cast_le.mpr h).trans hMhi
      have hks : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hterm : b/(k:ℝ) ≤ 9*b^(3/2:ℝ)/(k:ℝ)^2 := by
        have hx : b*Real.sqrt b = b^(3/2:ℝ) := by
          rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb,Real.rpow_one]
        apply (le_div_iff₀ (sq_pos_of_pos hks)).mpr
        calc
          _ = b*(k:ℝ) := by field_simp
          _ ≤ b*(9*Real.sqrt b) := mul_le_mul_of_nonneg_left hcast hb.le
          _ = _ := by rw [← hx]; ring
      have he : P.filter (fun z => k ≤ f z) = P.filter (fun z => k ≤ esPointDegree B z) := by
        ext z
        simp [f,h]
      rw [he]
      refine (hrich P B N k hplane hk).trans ?_
      change C*(b^(3/2:ℝ)/(k:ℝ)^2+b*(N:ℝ)/(k:ℝ)^3+b/(k:ℝ)) ≤ A/(k:ℝ)^2+T/(k:ℝ)^3
      dsimp only [A,T]
      calc
        _ ≤ C*(b^(3/2:ℝ)/(k:ℝ)^2+b*(N:ℝ)/(k:ℝ)^3+9*b^(3/2:ℝ)/(k:ℝ)^2) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hterm _) hC
        _ = _ := by simp only [div_eq_mul_inv]; ring
    · have he : P.filter (fun z => k ≤ f z) = ∅ := by ext z; simp [f,h]
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
  have hlow := mass_of_square_cube_tails_optimized P f M (fun z _ => min_le_left ..) hA hT htail
  change _ ≤ 4*p+2*p*Real.sqrt (A/p)+2*p*(T/p)^(1/3:ℝ) at hlow
  have hlow' : (∑ z ∈ P, (f z:ℝ)) ≤ 4*p+2*Real.sqrt (10*C)*p^(1/2:ℝ)*b^(3/4:ℝ)+
      2*C^(1/3:ℝ)*p^(2/3:ℝ)*(b*(N:ℝ))^(1/3:ℝ) := by
    refine hlow.trans_eq ?_
    have h₁ := mixed_sqrt_term hp hC hb
    have h₂ := mixed_cube_term hp hT
    rw [show 2*p*Real.sqrt (A/p) = 2*(p*Real.sqrt (A/p)) by ring,
      show 2*p*(T/p)^(1/3:ℝ) = 2*(p*(T/p)^(1/3:ℝ)) by ring,h₁,h₂]
    have hT' : T = C*(b*(N:ℝ)) := by dsimp only [T]; ring
    rw [hT',Real.mul_rpow hC (by positivity)]
    ring
  have hhigh : (∑ z ∈ Q, (esPointDegree B z:ℝ)) ≤ b+4*p+16*p^(1/2:ℝ)*b^(3/4:ℝ) := by
    rcases Q.eq_empty_or_nonempty with hQ|hQ
    · rw [hQ,Finset.sum_empty]
      positivity
    have he := es_excess_incidence Q hQ B
    dsimp only at he
    rw [← esPointDegree_sum B Q] at he
    let q : ℝ := Q.card
    let E := (∑ z ∈ Q, (esPointDegree B z:ℝ))-b
    have he' : E ≤ 4*q ∨ E^3 ≤ 64*b^2*q^2 := he
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have hqp : q ≤ p := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))
    have hcount : (M:ℝ)*q ≤ E+b := by
      dsimp only [E]
      rw [sub_add_cancel,mul_comm]
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum fun z (hz : z ∈ Q) => (Nat.cast_le.mpr (Finset.mem_filter.mp hz).2 :
          (M:ℝ) ≤ esPointDegree B z))
    have hqb := high_degree_count_of_excess hb hq hM₈ hMlo hcount he'
    have hm := high_degree_mass_of_excess hb hp.le hq hqp hqb he'
    dsimp only [E] at hm
    linarith only [hm]
  rw [← esPointDegree_sum B P]
  refine hsplit.trans ((add_le_add hlow' hhigh).trans ?_)
  have h₁ : 8 ≤ C' := by dsimp only [C']; linarith [Real.sqrt_nonneg (10*C),Real.rpow_nonneg hC (1/3)]
  have h₂ : 2*Real.sqrt (10*C)+16 ≤ C' := by dsimp only [C']; linarith [Real.rpow_nonneg hC (1/3)]
  have h₃ : 2*C^(1/3:ℝ) ≤ C' := by dsimp only [C']; linarith [Real.sqrt_nonneg (10*C)]
  change _ ≤ b+C'*(p^(1/2:ℝ)*b^(3/4:ℝ)+p^(2/3:ℝ)*(b*(N:ℝ))^(1/3:ℝ)+p)
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hp.le,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ p^(1/2:ℝ)*b^(3/4:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ p^(2/3:ℝ)*(b*(N:ℝ))^(1/3:ℝ) by positivity)]
end Diameter100.Klein
namespace Diameter100.Iteration
open scoped Classical
open Filter Annular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_annular_contacts_of_incidence_aux {C₀ : ℕ} (hregular : Klein.RegularIncidence C₀)
    (hconic : SublinearConicCap) (hmixed : MotionPointLineBound) (a : ℕ)
    (hloss : ∀ {L : ℝ}, 256 ≤ L → ∀ {J : ℕ}, 1 ≤ J → (J:ℝ) ≤ 64*L →
      let Q := ⌈diskLoss (256*(J:ℝ)^2)⌉₊
      1 ≤ Q ∧ (Q:ℝ) ≤ L^a) :
    ∃ B : ℕ, 0 < B ∧ ShortAnnularContactBound B := by
  obtain ⟨M₀,hconic⟩ := hconic
  obtain ⟨C',D,U,V,hC',hD,hU,hV,hmedium⟩ := medium_mass_of_point_line hmixed
  let C := 8*C₀
  have hbal : Klein.Balanced C := hregular.balanced
  let e : ℕ := ((1+a)*2+1)*121
  let v : ℕ := (2*a+1)*3
  let B : ℕ := e+2+(2*a+12)
  let F : ℝ := 4*C'*D^(1/2:ℝ)*384^(3/4:ℝ)
  let G : ℝ := 2*C'*D^(2/3:ℝ)*384^(1/3:ℝ)*U
  let I : ℝ := 2*C'*D*V
  let S : ℝ := 4096*((C:ℝ)+10)+F+G+I+1
  obtain ⟨n₀,hw⟩ := eventually_atTop.mp (eventually_short_conic_budget (e+2) v S)
  refine ⟨B,by dsimp only [B]; omega,max M₀ n₀,?_⟩
  intro A hs hm hM r hr hshort J hJ hJmax _ X _ hmr hsize hd _ _ _ blue hblue hn _ hblueHi H
  let n : ℝ := A.card
  let L := 1+Real.log n
  let m := X.card
  obtain ⟨K,hK,hKp⟩ := hconic A hs hm ((le_max_left _ _).trans hM)
  have hN : n₀ ≤ n := (le_max_right _ _).trans (hM.trans (density_le_card A))
  obtain ⟨hLS,hL,hn₁,hbudget⟩ := hw n hN
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hn₀ : 0 ≤ n := by linarith
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  have hconst : 4096*((C:ℝ)+10) ≤ L := by
    dsimp only [S] at hLS
    linarith only [hLS,hF,hG,hI]
  have hlarge : 512 ≤ L := by linarith only [hconst,Nat.cast_nonneg (α:=ℝ) C]
  have hcbudget := hbudget K (Nat.cast_nonneg _) hKp
  have hrbudget : (r:ℝ)*L^B ≤ n := (le_div_iff₀ (show 0 < L^B by positivity)).mp hshort.le
  have hrsmall : (r:ℝ)*L^(e+2) ≤ n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (by dsimp only [B]; omega)) (Nat.cast_nonneg r)).trans hrbudget
  let Q := ⌈diskLoss (256*(J:ℝ)^2)⌉₊
  have hpop : r ≤ m*Q := by
    have hceil : diskLoss (256*(J:ℝ)^2) ≤ (Q:ℝ) := Nat.le_ceil _
    have hreal : (r:ℝ) ≤ (m:ℝ)*(Q:ℝ) := hd.trans (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg m))
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact hreal
  obtain ⟨hQ₁,hQ⟩ := hloss (L:=L) (by linarith only [hlarge]) hJ hJmax
  obtain ⟨hH,hmH,hHm⟩ := short_motion_threshold_bounds hr hmr hsize hpop
  by_cases hlargeH : 2*(C+10) ≤ H
  · let s := H/(C+10)
    let k := (1024*Q*(C+10))^2
    let R := X ×ˢ X
    have hR : R.card = m^2 := by simp [R,m,pow_two]
    obtain ⟨hs₀,hk,hcard,hsl⟩ := short_isolated_cut_parameters hlargeH hQ₁ hmH
    have hs' : s ≤ m := (Nat.div_le_self _ _).trans hHm
    have hκ : (((2*(94*k+1))^121:ℕ):ℝ) ≤ L^e := by
      have hk' : k = ((1024*(C+10))*Q)^2 := by dsimp only [k]; ring
      rw [hk']
      refine short_cut_coefficient_of_log (by linarith) a (1024*(C+10)) Q ?_ hQ
      push_cast
      linarith only [hconst,Nat.cast_nonneg (α:=ℝ) C]
    have hKbudget : L^(e+2)*((K:ℝ)+1) ≤ n :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)).trans hcbudget
    have hsmall : L^(e+2)*(r:ℝ) ≤ n := by rwa [mul_comm]
    have hIsoErr := short_isolated_cut_error hL e C m r s K k hmr hs'
      (by linarith only [hconst,Nat.cast_nonneg (α:=ℝ) C]) hκ hKbudget hsmall
    have hIsoErr' : LocalList.remainder C s K k (m^2) ≤ A.card*m^2 := by
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      exact hIsoErr
    have hlow := low_contacts_of_balanced hbal hs₀ hk A R blue H hblue hn (hR.symm ▸ hcard) hK
    rw [hR] at hlow
    have hHr : (H:ℝ) ≤ n := by
      have hrn : (r:ℝ) ≤ n := (le_mul_of_one_le_right (Nat.cast_nonneg r) (one_le_pow₀ hL₁)).trans hrbudget
      exact (Nat.cast_le.mpr (hHm.trans hmr)).trans hrn
    have hlog : 1+Real.log H ≤ 2*L := by
      have hh := Real.log_le_log (Nat.cast_pos.mpr hH) hHr
      dsimp only [L,n]
      linarith only [hh,Real.log_natCast_nonneg A.card]
    have hFS : F ≤ L := by dsimp only [S] at hLS; linarith only [hLS,hG,hI,Nat.cast_nonneg (α:=ℝ) C]
    have hGS : G ≤ L := by dsimp only [S] at hLS; linarith only [hLS,hF,hI,Nat.cast_nonneg (α:=ℝ) C]
    have hIS : I ≤ L := by dsimp only [S] at hLS; linarith only [hLS,hF,hG,Nat.cast_nonneg (α:=ℝ) C]
    have hp : (r:ℝ) ≤ (m:ℝ)*L^a := (by exact_mod_cast hpop : (r:ℝ) ≤ (m:ℝ)*(Q:ℝ)).trans
      (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg m))
    have hblueHiR : (blue.card:ℝ) ≤ 384*(r:ℝ)*n := by
      have h := (Nat.cast_le (α := ℝ)).mpr hblueHi
      push_cast at h
      exact h
    have hErr := medium_radius_error hC' hD.le hU hV hn₀ hL₁ (Nat.cast_nonneg r) (Nat.cast_nonneg m)
      (Nat.cast_nonneg blue.card) (Nat.cast_le.mpr hmr) hblueHiR
      a B H (by dsimp only [B]; omega) hp hrbudget hlog
      (hFS.trans (le_self_pow₀ hL₁ (by decide : 2 ≠ 0)))
      (hGS.trans (le_self_pow₀ hL₁ (by decide : 3 ≠ 0)))
      (hIS.trans (le_self_pow₀ hL₁ (by dsimp only [B]; omega)))
    have hmed := hmedium A X blue hblue H
    have hmed' : (∑ t ∈ mediumMotions R H, ((carried R t.1 t.2).card:ℝ)*((carried blue t.1 t.2).card:ℝ)) ≤
        4*(H:ℝ)*blue.card+3*n*(m:ℝ)^2 := by
      exact hmed.trans (by linarith only [hErr])
    have hmedNat : (∑ t ∈ mediumMotions R H, (carried R t.1 t.2).card*(carried blue t.1 t.2).card) ≤
        4*H*blue.card+3*A.card*m^2 := by
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      exact hmed'
    nlinarith only [hlow,Nat.mul_le_mul_right blue.card hsl,hIsoErr',hmedNat]
  · have hrbound := radius_of_small_motion_threshold hr hQ₁ hpop (lt_of_not_ge hlargeH)
    have hrReal : (r:ℝ) ≤ L^(2*a+1) := calc
      _ ≤ (256*(2*((C:ℝ)+10)))*(Q:ℝ)^2 := by
        have hh : r ≤ 256*(2*(C+10))*Q^2 := hrbound.le
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] using (Nat.cast_le.mpr hh : (r:ℝ) ≤ _)
      _ ≤ L*(L^a)^2 := mul_le_mul (by linarith only [hconst,Nat.cast_nonneg (α:=ℝ) C])
        (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2) (sq_nonneg _) hL₀.le
      _ = _ := by rw [← pow_mul,← pow_succ',Nat.mul_comm a 2]
    have hr₃ : (r:ℝ)^3 ≤ L^v := by
      dsimp only [v]
      rw [pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg r) hrReal _
    have hκ : (((2*(94*(512*Q)^2+1))^121:ℕ):ℝ) ≤ L^e :=
      short_cut_coefficient_of_log (by linarith) a 512 Q (by exact hlarge) hQ
    have hscale : (2*(94*(512*Q)^2+1))^121*(K+1+r^3) ≤ A.card := by
      have hκ' := hκ.trans (pow_le_pow_right₀ hL₁ (show e ≤ e+2 by omega))
      have hbudget' := (mul_le_mul hκ' (add_le_add_right hr₃ ((K:ℝ)+1)) (by positivity) (by positivity)).trans hcbudget
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      push_cast at hbudget'
      exact hbudget'
    exact short_low_contacts_of_cubic A X blue hr hQ₁ hmr hsize hpop hblue hn hK hscale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_annular_contacts_of_incidence {C₀ : ℕ} (hregular : Klein.RegularIncidence C₀)
    (hconic : SublinearConicCap) (hmixed : MotionPointLineBound) :
    ∃ B : ℕ, 0 < B ∧ ShortAnnularContactBound B :=
  short_annular_contacts_of_incidence_aux hregular hconic hmixed 150002
    (by
      intro L hL J hJ hJmax
      exact short_disk_loss_le_log_power hL hJ hJmax)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_regular_conic_and_motion_incidence
    (hregular : ∃ C : ℕ, Klein.RegularIncidence C) (hconic : SublinearConicCap)
    (hmixed : MotionPointLineBound) : Erdos100PublicTarget := by
  obtain ⟨C,hC⟩ := hregular
  have hshort := short_annular_contacts_of_incidence hC hconic hmixed
  exact target_of_incidence_and_annular_contacts ⟨C,hC⟩ hconic hshort
end Diameter100.Iteration
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_affine_incidence_and_conic
    (htwo : ∃ C, Klein.ESIntersectionBound C)
    (hthree : Klein.ESAffineThreeRich) (hconic : SublinearConicCap) :
    Erdos100PublicTarget := by
  obtain ⟨C,hC⟩ := htwo
  obtain ⟨D,hD⟩ := hC.intersection_bound.regular_incidence
  exact target_of_regular_conic_and_motion_incidence ⟨D,hD⟩ hconic
    (Klein.motion_point_line_of_affine (Klein.es_affine_incidence_of_three_rich hthree))
end Diameter100.Iteration
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_flat_on_span_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hv : B v v = 0) (hw : B w w = 0)
    (h3 : B (s • v+t • w) (s • v+t • w) = 0) :
    ∀ z ∈ Submodule.span ℝ ({v,w} : Set V), B z z = 0 := by
  have hexpand (a b : ℝ) : B (a • v+b • w) (a • v+b • w) = a*b*(B v w+B w v) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hv,hw]
    ring
  have hcross : B v w+B w v = 0 := (mul_eq_zero.mp ((hexpand s t).symm.trans h3)).resolve_left
    (mul_ne_zero hs ht)
  intro z hz
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [hexpand,hcross,mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def restrictLine {ι : Type*} (x v : ι → ℝ) : MvPolynomial ι ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C fun i => Polynomial.C (x i)+Polynomial.X*Polynomial.C (v i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_restrictLine {ι : Type*} (x v : ι → ℝ) (P : MvPolynomial ι ℝ) (t : ℝ) :
    (restrictLine x v P).eval t = eval (fun i => x i+t*v i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [restrictLine]
  | add P Q hP hQ => rw [map_add,Polynomial.eval_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.eval_mul,map_mul,hP]
    simp [restrictLine, mul_comm t (v i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def directionalDerivative {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i : ι, C (v i)*pderiv i P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalDerivative_X {ι : Type*} [Fintype ι] (v : ι → ℝ) (j : ι) :
    directionalDerivative v (X j) = C (v j) := by
  classical
  unfold directionalDerivative
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [pderiv_X_of_ne (Ne.symm hi),mul_zero]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalDerivative_add {ι : Type*} [Fintype ι] (v : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    directionalDerivative v (P+Q) = directionalDerivative v P+directionalDerivative v Q := by
  simp only [directionalDerivative,map_add,mul_add,Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalDerivative_mul {ι : Type*} [Fintype ι] (v : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    directionalDerivative v (P*Q) = directionalDerivative v P*Q+P*directionalDerivative v Q := by
  simp only [directionalDerivative,pderiv_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem derivative_restrictLine {ι : Type*} [Fintype ι] (x v : ι → ℝ) (P : MvPolynomial ι ℝ) :
    Polynomial.derivative (restrictLine x v P) = restrictLine x v (directionalDerivative v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [restrictLine,directionalDerivative]
  | add P Q hP hQ => rw [map_add,Polynomial.derivative_add,hP,hQ,directionalDerivative_add,map_add]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.derivative_mul,hP,directionalDerivative_mul,map_add,map_mul,map_mul,
      directionalDerivative_X]
    simp [restrictLine]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directional_derivatives_of_contained_line {ι : Type*} [Fintype ι]
    (x v : ι → ℝ) (P : MvPolynomial ι ℝ) (h : ∀ t : ℝ, eval (fun i => x i+t*v i) P = 0) :
    eval x (directionalDerivative v P) = 0 ∧
      eval x (directionalDerivative v (directionalDerivative v P)) = 0 := by
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have h0 : restrictLine x v P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun t _ => ?_
    exact (eval_restrictLine x v P t).trans (h t)
  have h1 : restrictLine x v (directionalDerivative v P) = 0 := by
    rw [← derivative_restrictLine,h0,Polynomial.derivative_zero]
  have h2 : restrictLine x v (directionalDerivative v (directionalDerivative v P)) = 0 := by
    rw [← derivative_restrictLine,h1,Polynomial.derivative_zero]
  constructor
  · simpa only [eval_restrictLine,zero_mul,add_zero,Polynomial.eval_zero] using congrArg (Polynomial.eval 0) h1
  · simpa only [eval_restrictLine,zero_mul,add_zero,Polynomial.eval_zero] using congrArg (Polynomial.eval 0) h2
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def hessianAt {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => ∑ i, ∑ j, v i*w j*(eval x (pderiv i (pderiv j P))))
    (by
      intro v₁ v₂ w
      simp [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c v w
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (by
      intro v w₁ w₂
      simp [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro c v w
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_directionalDerivative {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (x v : ι → ℝ) : eval x (directionalDerivative v P) = ∑ j, v j * eval x (pderiv j P) := by
  simp only [directionalDerivative,map_sum,map_mul,eval_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_second_directionalDerivative {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (x v w : ι → ℝ) :
    eval x (directionalDerivative v (directionalDerivative w P)) = hessianAt P x v w := by
  simp only [directionalDerivative,map_sum,
    pderiv_C_mul,map_mul,eval_C,Finset.mul_sum,hessianAt,LinearMap.mk₂_apply,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_of_three_contained_lines {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x v w : ι → ℝ) (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hv : ∀ a : ℝ, eval (fun j => x j+a*v j) P = 0)
    (hw : ∀ a : ℝ, eval (fun j => x j+a*w j) P = 0)
    (hvw : ∀ a : ℝ, eval (fun j => x j+a*(s • v+t • w) j) P = 0)
    (hspan : ∀ z : ι → ℝ, eval x (directionalDerivative z P) = 0 →
      z ∈ Submodule.span ℝ ({v,w} : Set (ι → ℝ))) :
    ∀ z : ι → ℝ, eval x (directionalDerivative z P) = 0 → hessianAt P x z z = 0 := by
  have h₁ := (directional_derivatives_of_contained_line x v P hv).2
  have h₂ := (directional_derivatives_of_contained_line x w P hw).2
  have h₃ := (directional_derivatives_of_contained_line x (s • v+t • w) P hvw).2
  simp only [eval_second_directionalDerivative] at h₁ h₂ h₃
  intro z hz
  exact quadratic_flat_on_span_pair (hessianAt P x) v w hs ht h₁ h₂ h₃ z (hspan z hz)
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def addSlack (d : ℕ) :
    {v : Fin 3 → ℕ // (∑ i, v i) ≤ d} ≃ {v : Fin 4 → ℕ // (∑ i, v i) = d} where
  toFun v := ⟨Fin.cons (d-(∑ i, v.1 i)) v.1, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact Nat.sub_add_cancel v.2⟩
  invFun v := ⟨fun i => v.1 i.succ, by
    have h := v.2
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin 3, v.1 i.succ) ≤ d
    omega⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    simp
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := v.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero]
      omega
    · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finrank_polynomials_degree_le (d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ d) = (d+3).choose 3 := by
  let e₁ := (Finsupp.equivFunOnFinite : (Fin 3 →₀ ℕ) ≃ (Fin 3 → ℕ)).subtypeEquiv
    (p := fun u => u.sum (fun _ e => e) ≤ d) (q := fun u => (∑ i, u i) ≤ d)
    (by intro u; simp [Finsupp.sum_fintype])
  let e := e₁.trans ((addSlack d).trans (Sym.equivNatSumOfFintype (Fin 4) d).symm)
  change Module.finrank ℝ (restrictSupport ℝ {u : Fin 3 →₀ ℕ | u.sum (fun _ e => e) ≤ d}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  exact (Nat.card_congr e).trans (by rw [Sym.natCard_sym_eq_choose]; simpa [Nat.add_comm] using (Nat.choose_symm_add (a := d) (b := 3)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem six_mul_finrank_polynomials_degree_le (d : ℕ) :
    6*(Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ d):ℝ) =
      ((d:ℝ)+1)*((d:ℝ)+2)*((d:ℝ)+3) := by
  rw [finrank_polynomials_degree_le]
  have h := Nat.descFactorial_eq_factorial_mul_choose (d+3) 3
  norm_num [Nat.descFactorial_succ] at h
  exact_mod_cast (show 6*(d+3).choose 3 = (d+1)*(d+2)*(d+3) by
    simpa only [show Nat.factorial 3 = 6 by decide,mul_assoc] using h.symm)
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Poly3 := MvPolynomial (Fin 3) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev BoundedPolys (d : ℕ) := restrictTotalDegree (Fin 3) ℝ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mulBounded (P : Poly3) {a d : ℕ} (h : P.totalDegree+a ≤ d) :
    BoundedPolys a →ₗ[ℝ] BoundedPolys d where
  toFun f := ⟨P*f.1, (mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_mul ..).trans ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp f.2) _).trans h)⟩
  map_add' f g := Subtype.ext (mul_add P f.1 g.1)
  map_smul' c f := Subtype.ext (mul_smul_comm c P f.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mulBounded_injective {P : Poly3} (hP : P ≠ 0) {a d : ℕ} (h : P.totalDegree+a ≤ d) :
    Function.Injective (mulBounded P h) := by
  intro f g hfg
  exact Subtype.ext (mul_left_cancel₀ hP (congrArg Subtype.val hfg))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interpolation_rank_of_two_polynomials {α : Type*} [Fintype α]
    (P Q : Poly3) (hP : Prime P) (hPQ : ¬ P ∣ Q) (d : ℕ)
    (hd : P.totalDegree+Q.totalDegree ≤ d)
    (f : BoundedPolys d →ₗ[ℝ] (α → ℝ)) (hf : Function.Surjective f)
    (hvanish : ∀ p : BoundedPolys d, (P ∣ p.1 ∨ Q ∣ p.1) → f p = 0) :
    Fintype.card α + (d-P.totalDegree+3).choose 3 + (d-Q.totalDegree+3).choose 3 ≤
      (d+3).choose 3 + (d-(P.totalDegree+Q.totalDegree)+3).choose 3 := by
  have hQ : Q ≠ 0 := fun h => hPQ (h ▸ dvd_zero P)
  let p := P.totalDegree
  let q := Q.totalDegree
  have hdpq : p+q ≤ d := hd
  let u := mulBounded P (a := d-p) (d := d) (Nat.add_sub_of_le (show p ≤ d by omega)).le
  let v := mulBounded Q (a := d-q) (d := d) (Nat.add_sub_of_le (show q ≤ d by omega)).le
  let w := mulBounded (P*Q) (a := d-(p+q)) (d := d)
    (by rw [totalDegree_mul_of_isDomain hP.ne_zero hQ]; omega)
  let U := LinearMap.range u
  let V := LinearMap.range v
  let W := LinearMap.range w
  have hUV : U ⊔ V ≤ LinearMap.ker f := by
    apply sup_le
    · intro g hg
      rcases LinearMap.mem_range.mp hg with ⟨b,rfl⟩
      exact hvanish _ (Or.inl ⟨b.1,rfl⟩)
    · intro g hg
      rcases LinearMap.mem_range.mp hg with ⟨b,rfl⟩
      exact hvanish _ (Or.inr ⟨b.1,rfl⟩)
  have hcap : U ⊓ V ≤ W := by
    intro g hg
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (show g ∈ U ∧ g ∈ V from hg)
    have he : P*a.1 = Q*b.1 := (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm
    have hdiv : P ∣ Q*b.1 := ⟨a.1,he.symm⟩
    obtain ⟨c,hc⟩ := (hP.dvd_or_dvd hdiv).resolve_left hPQ
    have hcd : c.totalDegree ≤ d-(p+q) := by
      by_cases h : c = 0
      · simp [h]
      have hg' := (mem_restrictTotalDegree _ _ _).mp g.2
      rw [← hb] at hg'
      change (Q*b.1).totalDegree ≤ d at hg'
      rw [hc,totalDegree_mul_of_isDomain hQ (mul_ne_zero hP.ne_zero h),
        totalDegree_mul_of_isDomain hP.ne_zero h] at hg'
      omega
    apply LinearMap.mem_range.mpr
    refine ⟨⟨c,(mem_restrictTotalDegree _ _ _).mpr hcd⟩,?_⟩
    rw [← hb]
    apply Subtype.ext
    change P*Q*c = Q*b.1
    rw [hc]
    ring
  have hu : Module.finrank ℝ U = (d-p+3).choose 3 :=
    (LinearMap.finrank_range_of_inj (mulBounded_injective hP.ne_zero _)).trans (finrank_polynomials_degree_le _)
  have hv : Module.finrank ℝ V = (d-q+3).choose 3 :=
    (LinearMap.finrank_range_of_inj (mulBounded_injective hQ _)).trans (finrank_polynomials_degree_le _)
  have hw : Module.finrank ℝ W = (d-(p+q)+3).choose 3 :=
    (LinearMap.finrank_range_of_inj (mulBounded_injective (mul_ne_zero hP.ne_zero hQ) _)).trans
      (finrank_polynomials_degree_le _)
  have hlift := Submodule.finrank_mono hUV
  have hcut := Submodule.finrank_mono hcap
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hNull := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_pi_fintype,
    finrank_polynomials_degree_le] at hNull
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at hNull
  change Fintype.card α + (d-p+3).choose 3 + (d-q+3).choose 3 ≤ (d+3).choose 3 + (d-(p+q)+3).choose 3
  omega
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hilbert_difference_cubic (d p q : ℝ) :
    (d+1)*(d+2)*(d+3) + (d-p-q+1)*(d-p-q+2)*(d-p-q+3) -
      (d-p+1)*(d-p+2)*(d-p+3) - (d-q+1)*(d-q+2)*(d-q+3) =
      6*p*q*(d+2-(p+q)/2) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_bound_of_interpolation_ranks (N p q A : ℕ) (hA : p+q ≤ A)
    (h : ∀ s : ℕ,
      N*s + (s+A-p+3).choose 3 + (s+A-q+3).choose 3 ≤
        (s+A+3).choose 3 + (s+A-(p+q)+3).choose 3) :
    N ≤ p*q := by
  by_contra! hN
  let s := p*q*(A+2)+1
  let d := s+A
  have hd : p+q ≤ d := hA.trans (Nat.le_add_left ..)
  have hdim := h s
  have hdim' : (N:ℝ)*s +
      Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ (d-p)) +
      Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ (d-q)) ≤
      Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ d) +
      Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ (d-(p+q))) := by
    simp only [finrank_polynomials_degree_le]
    exact_mod_cast hdim
  have hpoly := hilbert_difference_cubic d p q
  have h₀ := six_mul_finrank_polynomials_degree_le d
  have h₁ := six_mul_finrank_polynomials_degree_le (d-p)
  have h₂ := six_mul_finrank_polynomials_degree_le (d-q)
  have h₃ := six_mul_finrank_polynomials_degree_le (d-(p+q))
  rw [Nat.cast_sub (show p ≤ d by omega)] at h₁
  rw [Nat.cast_sub (show q ≤ d by omega)] at h₂
  rw [Nat.cast_sub hd,Nat.cast_add p q,sub_add_eq_sub_sub] at h₃
  have hbound : (N:ℝ)*s ≤ (p:ℝ)*q*((d:ℝ)+2-((p:ℝ)+q)/2) := by
    linarith only [hdim',h₀,h₁,h₂,h₃,hpoly]
  have hmajor := mul_le_mul_of_nonneg_left
    (show (d:ℝ)+2-((p:ℝ)+q)/2 ≤ (d:ℝ)+2 by linarith only [show 0 ≤ ((p:ℝ)+q)/2 by positivity]) (show 0 ≤ (p:ℝ)*q by positivity)
  have hminor : ((p:ℝ)*q+1)*(s:ℝ) ≤ (N:ℝ)*s := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show p*q+1 ≤ N by omega)) (Nat.cast_nonneg _)
  have hcontr := hminor.trans (hbound.trans hmajor)
  have hD : (d:ℝ) = s+A := by simp only [d,Nat.cast_add]
  have hS : (s:ℝ) = (p:ℝ)*q*((A:ℝ)+2)+1 := by simp only [s,Nat.cast_add,Nat.cast_mul,Nat.cast_one, Nat.cast_ofNat]
  rw [hD] at hcontr
  nlinarith only [hS,hcontr]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def evalBounded {α : Type*} (x : α → Fin 3 → ℝ) (d : ℕ) :
    BoundedPolys d →ₗ[ℝ] (α → ℝ) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap.comp (BoundedPolys d).subtype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalBounded_apply {α : Type*} (x : α → Fin 3 → ℝ) (d : ℕ) (P : BoundedPolys d) (i : α) :
    evalBounded x d P i = eval (x i) (P : Poly3) := by
  change aeval (x i) (P : Poly3) = _
  rw [aeval_def]
  exact eval₂_id _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_prod_coordinate_differences {α : Type*} (s : Finset α) (i : α → Fin 3) (c : α → ℝ) :
    (∏ a ∈ s, (X (i a)-C (c a) : Poly3)).totalDegree ≤ s.card := by
  apply (totalDegree_finsetProd ..).trans
  calc
    (∑ a ∈ s, (X (i a)-C (c a) : Poly3).totalDegree) ≤ ∑ _ ∈ s, 1 := by
      refine Finset.sum_le_sum fun a _ => (totalDegree_sub ..).trans ?_
      simp
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_layers_surjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : Fin 3) (x : ι × κ → Fin 3 → ℝ) (t : κ → ℝ) (ht : Function.Injective t)
    (hx : ∀ i j, x (i,j) k = t j) (hinj : ∀ j, Function.Injective (fun i => x (i,j)))
    (d : ℕ) (hd : Fintype.card ι+Fintype.card κ ≤ d) :
    Function.Surjective (evalBounded x d) := by
  classical
  have hsep (z : ι × κ) : ∃ P : BoundedPolys d,
      ∀ w : ι × κ, evalBounded x d P w = if z = w then 1 else 0 := by
    let V := Finset.univ.erase z.2
    let U := Finset.univ.erase z.1
    have hc (i : ι) (hi : i ≠ z.1) : ∃ a : Fin 3, x z a ≠ x (i,z.2) a := by
      by_contra! h
      exact hi ((hinj z.2 (funext h)).symm)
    let c (i : ι) : Fin 3 := if hi : i ≠ z.1 then (hc i hi).choose else 0
    have hc' (i : ι) (hi : i ∈ U) : x z (c i) ≠ x (i,z.2) (c i) := by
      have h := (Finset.mem_erase.mp hi).1
      simpa only [c,dite_eq_left h] using (hc i h).choose_spec
    let A : Poly3 := ∏ j ∈ V, (X k-C (t j))
    let B : Poly3 := ∏ i ∈ U, (X (c i)-C (x (i,z.2) (c i)))
    have hdA : A.totalDegree ≤ V.card := degree_prod_coordinate_differences _ _ _
    have hdB : B.totalDegree ≤ U.card := degree_prod_coordinate_differences _ _ _
    have hdP : (A*B).totalDegree ≤ d := by
      refine (totalDegree_mul ..).trans ((Nat.add_le_add hdA hdB).trans ?_)
      have hV : V.card ≤ Fintype.card κ := Finset.card_le_univ _
      have hU : U.card ≤ Fintype.card ι := Finset.card_le_univ _
      omega
    have hnA : eval (x z) A ≠ 0 := by
      rw [show eval (x z) A = ∏ j ∈ V, (x z k-t j) by simp [A,map_prod]]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
      rw [show x z k = t z.2 from hx z.1 z.2]
      exact fun he => (Finset.mem_erase.mp hj).1 (ht he.symm)
    have hnB : eval (x z) B ≠ 0 := by
      rw [show eval (x z) B = ∏ i ∈ U, (x z (c i)-x (i,z.2) (c i)) by simp [B,map_prod]]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hc' i hi)
    let a := eval (x z) (A*B)
    have ha : a ≠ 0 := by dsimp only [a]; rw [map_mul]; exact mul_ne_zero hnA hnB
    refine ⟨⟨C a⁻¹*(A*B),(mem_restrictTotalDegree _ _ _).mpr ?_⟩,?_⟩
    · exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using hdP)
    intro w
    rw [evalBounded_apply]
    change eval (x w) (C a⁻¹*(A*B)) = _
    rw [map_mul,eval_C]
    by_cases hzw : z = w
    · subst w
      rw [ite_eq_left rfl,inv_mul_cancel₀ ha]
    rw [ite_eq_right hzw,map_mul]
    have hn (j : κ) (hj : j ≠ z.2) : eval (x (w.1,j)) A = 0 := by
      rw [show eval (x (w.1,j)) A = ∏ v ∈ V, (t j-t v) by simp [A,map_prod,hx]]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (sub_self _)
    by_cases h₂ : w.2 = z.2
    · have h₁ : w.1 ≠ z.1 := fun he => hzw (Prod.ext he.symm h₂.symm)
      have hn' : eval (x w) B = 0 := by
        rw [show eval (x w) B = ∏ i ∈ U, (x w (c i)-x (i,z.2) (c i)) by simp [B,map_prod]]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h₁,Finset.mem_univ _⟩)
        rw [show (w.1,z.2) = w from Prod.ext rfl h₂.symm,sub_self]
      rw [hn',mul_zero,mul_zero]
    · rw [show eval (x w) A = 0 from hn w.2 h₂,zero_mul,mul_zero]
  choose P hP using hsep
  intro g
  refine ⟨∑ z, g z • P z,?_⟩
  ext w
  simp [hP,Finset.sum_ite_eq',mul_ite]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slicePoint {ι : Type*} (a b : ι → Fin 3 → ℝ) (i : ι) (t : ℝ) : Fin 3 → ℝ :=
  fun k => a i k+t*b i k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision_subsingleton {ι : Type*} (a b : ι → Fin 3 → ℝ)
    (h : Function.Injective fun i => (a i,b i)) {i j : ι} (hij : i ≠ j) :
    {t : ℝ | slicePoint a b i t = slicePoint a b j t}.Subsingleton := by
  intro t ht u hu
  by_contra htu
  have hv : b i = b j := by
    funext k
    have ht' := congrFun ht k
    have hu' := congrFun hu k
    change a i k+t*b i k = a j k+t*b j k at ht'
    change a i k+u*b i k = a j k+u*b j k at hu'
    have hf : (t-u)*(b i k-b j k) = 0 := by nlinarith only [ht',hu']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr htu))
  have ha : a i = a j := by
    funext k
    have ht' := congrFun ht k
    change a i k+t*b i k = a j k+t*b j k at ht'
    rw [hv] at ht'
    exact add_right_cancel ht'
  exact hij (h (Prod.ext ha hv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_distinct_slices {ι : Type*} [Fintype ι] (a b : ι → Fin 3 → ℝ)
    (h : Function.Injective fun i => (a i,b i)) (s : ℕ) :
    ∃ t : Fin s → ℝ, Function.Injective t ∧ ∀ j, Function.Injective fun i => slicePoint a b i (t j) := by
  let K : ι × ι → Set ℝ := fun ij =>
    if ij.1 = ij.2 then ∅ else {t | slicePoint a b ij.1 t = slicePoint a b ij.2 t}
  have hfin : (⋃ ij, K ij).Finite := by
    apply Set.finite_iUnion
    intro ij
    by_cases hij : ij.1 = ij.2
    · simp [K,hij]
    · rw [show K ij = _ from ite_eq_right hij]
      exact (collision_subsingleton a b h hij).finite
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective
  obtain ⟨T,hT,hcard⟩ := hfin.infinite_compl.exists_subset_card_eq s
  let e := (T.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j).1,Subtype.val_injective.comp e.injective,?_⟩
  intro j i i' hi
  by_contra hneq
  have ht : (e j).1 ∈ (⋃ ij, K ij) := Set.mem_iUnion.mpr ⟨(i,i'),by simpa [K,hneq] using hi⟩
  exact (hT (e j).2) ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_graph_line_count {ι : Type*} [Fintype ι]
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (ha : ∀ i, a i k = 0) (hb : ∀ i, b i k = 1)
    (h : Function.Injective fun i => (a i,b i)) (P Q : Poly3) (hP : Prime P) (hPQ : ¬ P ∣ Q)
    (hvanish : ∀ i t, eval (slicePoint a b i t) P = 0 ∧ eval (slicePoint a b i t) Q = 0) :
    Fintype.card ι ≤ P.totalDegree*Q.totalDegree := by
  let N := Fintype.card ι
  let p := P.totalDegree
  let q := Q.totalDegree
  let A := N+p+q
  apply product_bound_of_interpolation_ranks N p q A (by dsimp only [A]; omega)
  intro s
  obtain ⟨t,ht,hinj⟩ := exists_distinct_slices a b h s
  let x (ij : ι × Fin s) := slicePoint a b ij.1 (t ij.2)
  have hx (i : ι) (j : Fin s) : x (i,j) k = t j := by simp [x,slicePoint,ha,hb]
  let d := s+A
  have hd : Fintype.card ι + Fintype.card (Fin s) ≤ d := by
    simp only [Fintype.card_fin]
    dsimp only [N,A,d]
    omega
  have hpq : P.totalDegree+Q.totalDegree ≤ d := by dsimp only [d,A,p,q]; omega
  have hc := interpolation_rank_of_two_polynomials P Q hP hPQ d hpq (evalBounded x d)
    (eval_layers_surjective k x t ht hx hinj d hd) (by
      intro f hdiv
      funext ij
      rw [evalBounded_apply]
      change eval (x ij) (f : Poly3) = 0
      have hz := hvanish ij.1 (t ij.2)
      rcases hdiv with ⟨g,hg⟩|⟨g,hg⟩
      · rw [hg,map_mul,show eval (x ij) P = 0 from hz.1,zero_mul]
      · rw [hg,map_mul,show eval (x ij) Q = 0 from hz.2,zero_mul])
  simpa only [Fintype.card_prod,Fintype.card_fin] using hc
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_pderiv_strict {P : Poly3} (i : Fin 3) (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hP : 0 < P.totalDegree := by
    by_contra! hzero
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hzero)
    exact h (by rw [hC,pderiv_C])
  apply Nat.lt_of_le_pred hP
  refine Finset.sup_le fun m hm => ?_
  have hn : P.coeff (m+Finsupp.single i 1) ≠ 0 := by
    have hcoeff := mem_support_iff.mp hm
    rw [coeff_pderiv] at hcoeff
    exact (mul_ne_zero_iff.mp hcoeff).1
  have hdeg := le_totalDegree (mem_support_iff.mpr hn)
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hdeg
  rw [Finsupp.sum_fintype _ _ (by simp),Nat.pred_eq_sub_one]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pderiv_ne_zero {P : Poly3} (hP : Prime P) : ∃ i : Fin 3, pderiv i P ≠ 0 := by
  by_contra! h
  have he : P.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    have hm₀ : m = 0 := by
      ext i
      by_contra hi
      have hle : Finsupp.single i 1 ≤ m := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Finsupp.single_eq_same] using Nat.one_le_iff_ne_zero.mpr hi
        · simp [Finsupp.single_eq_of_ne hj,zero_le]
      have hne := mem_support_iff.mp hm
      have heq : (m-Finsupp.single i 1)+Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
      have hz := coeff_pderiv (i:=i) P (m-Finsupp.single i 1)
      rw [h i,heq] at hz
      change 0 = _ at hz
      exact (mul_ne_zero hne (by positivity)) hz.symm
    simp [hm₀]
  have hc := totalDegree_eq_zero_iff_eq_C.mp he
  have hn : P.coeff 0 ≠ 0 := fun h => hP.ne_zero (by rw [hc,h,map_zero])
  exact hP.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tangent_test_not_dvd (U A B C : Polynomial ℝ) (hU : U ≠ 0) (h0 : U.eval 0 = 0)
    (h1 : U.derivative.eval 0 = 0) (hA : A.eval 0 ≠ 0) :
    ¬ U ∣ A*A*U.derivative.derivative-A*U.derivative*B+U.derivative*U.derivative*C := by
  have hc : ∃ j, U.coeff j ≠ 0 := by
    by_contra! h
    exact hU (Polynomial.ext fun j => by simpa only [Polynomial.coeff_zero] using h j)
  let m := Nat.find hc
  have hm : U.coeff m ≠ 0 := Nat.find_spec hc
  have hbelow {k : ℕ} (hk : k < m) : U.coeff k = 0 :=
    not_not.mp (Nat.find_min hc hk)
  have hU0 : U.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero _).trans h0
  have hU1 : U.coeff 1 = 0 := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,zero_add,Nat.cast_zero,Nat.cast_one,mul_one] using h1
  have htwo : 2 ≤ m := by
    by_contra! h
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with e|e
    · exact hm (e.symm ▸ hU0)
    · exact hm (e.symm ▸ hU1)
  let k := m-1
  have hUm : X^k ∣ U := Polynomial.X_pow_dvd_iff.mpr fun j hj => hbelow (by omega)
  have hDm : X^k ∣ U.derivative := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    rw [Polynomial.coeff_derivative,hbelow (show j+1 < m by omega),zero_mul]
  have hA' : ¬ X ∣ A*A := by
    rintro ⟨T,hT⟩
    have hh := congrArg (Polynomial.eval 0) hT
    rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,zero_mul] at hh
    exact mul_ne_zero hA hA hh
  intro hdvd
  have hg := hUm.trans hdvd
  have hB' : X^k ∣ A*U.derivative*B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hDm A) _
  have hC' : X^k ∣ U.derivative*U.derivative*C :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hDm _) _
  have hProd : X^k ∣ (A*A)*U.derivative.derivative := by
    convert dvd_add (dvd_sub hg hC') hB' using 1
    ring
  have hDD := Polynomial.prime_X.pow_dvd_of_dvd_mul_left k hA' hProd
  have hz := Polynomial.X_pow_dvd_iff.mp hDD (m-2) (by omega)
  rw [Polynomial.coeff_derivative,Polynomial.coeff_derivative,show m-2+1+1=m by omega] at hz
  exact (mul_ne_zero (mul_ne_zero hm (by positivity)) (by positivity)) hz
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def directionalFlatTest {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ)
    (v w : κ → ℝ) : MvPolynomial κ ℝ :=
  let A := directionalDerivative w P
  let U := directionalDerivative v P
  A*A*directionalDerivative v U -
    A*U*(directionalDerivative v A+directionalDerivative w U) +
    U*U*directionalDerivative w A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tangent_combination {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ)
    (x v w : κ → ℝ) :
    eval x (directionalDerivative ((eval x (directionalDerivative w P)) • v -
      (eval x (directionalDerivative v P)) • w) P) = 0 := by
  let a := eval x (directionalDerivative w P)
  let b := eval x (directionalDerivative v P)
  change eval x (directionalDerivative (a • v-b • w) P) = 0
  have he₁ := eval_directionalDerivative P x v
  have he₂ := eval_directionalDerivative P x w
  change b = _ at he₁
  change a = _ at he₂
  rw [eval_directionalDerivative]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  rw [← he₁,← he₂]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_directionalFlatTest {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ)
    (x v w : κ → ℝ) :
    eval x (directionalFlatTest P v w) =
      let a := eval x (directionalDerivative w P)
      let b := eval x (directionalDerivative v P)
      hessianAt P x (a • v-b • w) (a • v-b • w) := by
  dsimp only
  simp only [directionalFlatTest,map_add,map_sub,map_mul,eval_second_directionalDerivative,
    LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalFlatTest_eval_zero {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ)
    (x v w : κ → ℝ)
    (h : ∀ z : κ → ℝ, eval x (directionalDerivative z P) = 0 → hessianAt P x z z = 0) :
    eval x (directionalFlatTest P v w) = 0 := by
  rw [eval_directionalFlatTest]
  exact h _ (tangent_combination P x v w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem not_dvd_directionalFlatTest {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ)
    (x v w : κ → ℝ) (hU : restrictLine x v P ≠ 0) (h0 : eval x P = 0)
    (h1 : eval x (directionalDerivative v P) = 0)
    (hA : eval x (directionalDerivative w P) ≠ 0) :
    ¬ P ∣ directionalFlatTest P v w := by
  let U := restrictLine x v P
  let A := restrictLine x v (directionalDerivative w P)
  let B := restrictLine x v (directionalDerivative v (directionalDerivative w P)+
    directionalDerivative w (directionalDerivative v P))
  let C := restrictLine x v (directionalDerivative w (directionalDerivative w P))
  have hU₀ : U.eval 0 = 0 := by simpa only [U,eval_restrictLine,zero_mul,add_zero] using h0
  have hU₁ : U.derivative.eval 0 = 0 := by
    simpa only [U,derivative_restrictLine,eval_restrictLine,zero_mul,add_zero] using h1
  have hA₀ : A.eval 0 ≠ 0 := by simpa only [A,eval_restrictLine,zero_mul,add_zero] using hA
  intro h
  have hm := map_dvd (restrictLine x v) h
  apply tangent_test_not_dvd U A B C hU hU₀ hU₁ hA₀
  convert hm using 1
  simp only [U,A,B,C,directionalFlatTest,map_mul,map_sub,map_add,derivative_restrictLine]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalDerivative_totalDegree_le (P : Poly3) (v : Fin 3 → ℝ) :
    (directionalDerivative v P).totalDegree ≤ P.totalDegree := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  by_cases h : pderiv i P = 0
  · simp [h]
  · exact (degree_pderiv_strict i h).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directionalFlatTest_totalDegree (P : Poly3) (v w : Fin 3 → ℝ) :
    (directionalFlatTest P v w).totalDegree ≤ 3*P.totalDegree := by
  let d := P.totalDegree
  let A := directionalDerivative w P
  let U := directionalDerivative v P
  have hA : A.totalDegree ≤ d := directionalDerivative_totalDegree_le P w
  have hU : U.totalDegree ≤ d := directionalDerivative_totalDegree_le P v
  have hu₂ := (directionalDerivative_totalDegree_le U v).trans hU
  have hw₂ := (directionalDerivative_totalDegree_le A w).trans hA
  have huv := (directionalDerivative_totalDegree_le A v).trans hA
  have hvu := (directionalDerivative_totalDegree_le U w).trans hU
  have hmix : (directionalDerivative v A+directionalDerivative w U).totalDegree ≤ d :=
    (totalDegree_add ..).trans (max_le huv hvu)
  have hm {F G H : Poly3} (hF : F.totalDegree ≤ d) (hG : G.totalDegree ≤ d) (hH : H.totalDegree ≤ d) :
      (F*G*H).totalDegree ≤ 3*d :=
    (totalDegree_mul ..).trans (by have h := totalDegree_mul F G; omega)
  change ((A*A*directionalDerivative v U-A*U*(directionalDerivative v A+directionalDerivative w U))+
    U*U*directionalDerivative w A).totalDegree ≤ 3*d
  exact (totalDegree_add ..).trans (max_le ((totalDegree_sub ..).trans (max_le (hm hA hA hu₂) (hm hA hU hmix)))
    (hm hU hU hw₂))
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gradientForm (g : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, g i • LinearMap.proj i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gradientForm_apply (g u : Fin 3 → ℝ) : gradientForm g u = ∑ i, u i*g i := by
  simp [gradientForm,mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gradientForm_single (g : Fin 3 → ℝ) (i : Fin 3) :
    gradientForm g (Pi.single i 1) = g i := by
  rw [gradientForm_apply]
  simp [Pi.single_apply,ite_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def affinePlanePolynomial (x g : Fin 3 → ℝ) : Poly3 :=
  ∑ i : Fin 3, C (g i)*(X i-C (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affinePlanePolynomial_eval (x g u : Fin 3 → ℝ) :
    eval (x+u) (affinePlanePolynomial x g) = gradientForm g u := by
  rw [gradientForm_apply]
  simp [affinePlanePolynomial,Pi.add_apply,mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affinePlanePolynomial_degree (x g : Fin 3 → ℝ) :
    (affinePlanePolynomial x g).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub ..).trans (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tangent_basis_for_plane (g : Fin 3 → ℝ) {j : Fin 3} (hj : g j ≠ 0)
    {k l : Fin 3} (hk : j ≠ k) (hl : j ≠ l) (hkl : k ≠ l) :
    ∃ u v : Fin 3 → ℝ, gradientForm g u = 0 ∧ gradientForm g v = 0 ∧
      u k = 1 ∧ v k = 0 ∧ u l = 0 ∧ v l = 1 := by
  let a : Fin 3 → ℝ := Pi.single j 1
  let u := Pi.single k (1:ℝ)-(g k/g j) • a
  let v := Pi.single l (1:ℝ)-(g l/g j) • a
  have hzero (i : Fin 3) : gradientForm g (Pi.single i 1-(g i/g j) • a) = 0 := by
    simp only [a,map_sub,map_smul,gradientForm_single,smul_eq_mul,div_mul_cancel₀ _ hj,sub_self]
  refine ⟨u,v,hzero _,hzero _,?_,?_,?_,?_⟩
  all_goals simp [u,v,a,hk,hl,hkl,hkl.symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem not_entire_affine_plane (P : Poly3) (x g : Fin 3 → ℝ) (j : Fin 3) (hj : g j ≠ 0)
    (hP : Prime P) (hd : 1 < P.totalDegree) :
    ∃ v : Fin 3 → ℝ, gradientForm g v = 0 ∧ eval (x+v) P ≠ 0 := by
  by_contra! h
  have hcoords : ∀ j : Fin 3, ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide
  obtain ⟨k,l,hk,hl,hkl⟩ := hcoords j
  obtain ⟨u,v,hu,hv,huk,hvk,hul,hvl⟩ := tangent_basis_for_plane g hj hk hl hkl
  let N := P.totalDegree+1
  let a (i : Fin N) := x-(x k) • u+(i.val:ℝ) • v
  let b (_i : Fin N) := u
  have hak (i : Fin N) : a i k = 0 := by simp [a,huk,hvk]
  have hbk (i : Fin N) : b i k = 1 := huk
  have hinj : Function.Injective (fun i => (a i,b i)) := by
    intro i i' hi
    have he := congrFun (congrArg Prod.fst hi) l
    simp only [a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hul,hvl,mul_zero,mul_one,sub_zero] at he
    apply Fin.ext
    exact_mod_cast (add_left_cancel he)
  let L := affinePlanePolynomial x g
  have hL₀ : L ≠ 0 := by
    intro hL
    have he := affinePlanePolynomial_eval x g (Pi.single j 1)
    change eval (x+Pi.single j 1) L = gradientForm g (Pi.single j 1) at he
    rw [hL,map_zero,gradientForm_single] at he
    exact hj he.symm
  have hL := affinePlanePolynomial_degree x g
  change L.totalDegree ≤ 1 at hL
  have hdiv : ¬ P ∣ L := by
    rintro ⟨Q,hQ⟩
    have hQ₀ : Q ≠ 0 := fun h' => hL₀ (by rw [hQ,h',mul_zero])
    rw [hQ,totalDegree_mul_of_isDomain hP.ne_zero hQ₀] at hL
    omega
  have hcount := common_graph_line_count k a b hak hbk hinj P L hP hdiv (by
    intro i t
    let w := (t-x k) • u+(i.val:ℝ) • v
    have hw : gradientForm g w = 0 := by simp [w,hu,hv]
    have he : slicePoint a b i t = x+w := by
      funext c
      simp only [slicePoint,a,b,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact ⟨h w hw,(affinePlanePolynomial_eval x g w).trans hw⟩)
  rw [Fintype.card_fin] at hcount
  have ht := hcount.trans (Nat.mul_le_mul_left P.totalDegree hL)
  dsimp only [N] at ht
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_noncontained_tangent (P : Poly3) (hP : Prime P) (hd : 1 < P.totalDegree)
    (x : Fin 3 → ℝ) (w : Fin 3 → ℝ) (hw : eval x (directionalDerivative w P) ≠ 0) :
    ∃ v : Fin 3 → ℝ, eval x (directionalDerivative v P) = 0 ∧ restrictLine x v P ≠ 0 := by
  let g (i : Fin 3) := eval x (pderiv i P)
  obtain ⟨j,hj⟩ : ∃ i, g i ≠ 0 := by
    by_contra! h
    apply hw
    rw [eval_directionalDerivative]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (Or.inr (h i))
  obtain ⟨v,hv,hn⟩ := not_entire_affine_plane P x g j hj hP hd
  refine ⟨v,(eval_directionalDerivative P x v).trans ((gradientForm_apply g v).symm.trans hv),?_⟩
  intro h
  apply hn
  have he := eval_restrictLine x v P 1
  rw [h,Polynomial.eval_zero] at he
  change eval (fun i => x i+v i) P = 0
  simpa only [one_mul] using he.symm
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directions_span_tangent {P : Poly3} {x u v w : Fin 3 → ℝ}
    (hu : eval x (directionalDerivative u P) ≠ 0)
    (hv : eval x (directionalDerivative v P) = 0)
    (hw : eval x (directionalDerivative w P) = 0)
    (k : Fin 3) (hvk : v k = 1) (hwk : w k = 1) (hvw : v ≠ w) :
    ∀ z : Fin 3 → ℝ, eval x (directionalDerivative z P) = 0 →
      z ∈ Submodule.span ℝ ({v,w} : Set (Fin 3 → ℝ)) := by
  let L := gradientForm fun i => eval x (pderiv i P)
  have hL (z : Fin 3 → ℝ) : L z = eval x (directionalDerivative z P) :=
    (gradientForm_apply ..).trans (eval_directionalDerivative ..).symm
  have hn : L u ≠ 0 := fun h => hu ((hL u).symm.trans h)
  have hsurj : Function.Surjective L := by
    intro a
    refine ⟨(a/L u) • u,?_⟩
    simp only [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self] at hdim
  have hamb : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    simp
  have hker : Module.finrank ℝ (LinearMap.ker L) = 2 := by omega
  have hv₀ : v ≠ 0 := by
    intro h
    have he : (0 : Fin 3 → ℝ) k = 1 := (congrFun h k).symm.trans hvk
    simp at he
  have hli : LinearIndependent ℝ (![v,w] : Fin 2 → Fin 3 → ℝ) := (LinearIndependent.pair_iff' hv₀).mpr (by
    intro a h
    have he : a = 1 := by
      simpa only [Pi.smul_apply,smul_eq_mul,hvk,hwk,mul_one] using congrFun h k
    exact hvw (by simpa only [he,one_smul] using h))
  have heq : Set.range (![v,w] : Fin 2 → Fin 3 → ℝ) = {v,w} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro h'
      rcases Set.mem_insert_iff.mp h' with rfl|h'
      · exact ⟨0,rfl⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h').symm⟩
  have hs : Submodule.span ℝ ({v,w} : Set (Fin 3 → ℝ)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro z hz
    change z ∈ LinearMap.ker L
    rw [LinearMap.mem_ker,hL]
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact hv
    · rwa [Set.mem_singleton_iff.mp hz]
  have hspan := finrank_span_eq_card hli
  rw [heq,Fintype.card_fin] at hspan
  have hsame := Submodule.eq_of_le_of_finrank_le hs (hker.trans hspan.symm).le
  intro z hz
  rw [hsame,LinearMap.mem_ker,hL]
  exact hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_of_three_graph_directions {P : Poly3} {x u v w z : Fin 3 → ℝ}
    (hu : eval x (directionalDerivative u P) ≠ 0) (k : Fin 3) (hvk : v k = 1) (hwk : w k = 1) (hzk : z k = 1)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hv : ∀ t : ℝ, eval (fun i => x i+t*v i) P = 0)
    (hw : ∀ t : ℝ, eval (fun i => x i+t*w i) P = 0)
    (hz : ∀ t : ℝ, eval (fun i => x i+t*z i) P = 0) :
    ∀ a : Fin 3 → ℝ, eval x (directionalDerivative a P) = 0 → hessianAt P x a a = 0 := by
  have hspan := directions_span_tangent hu (directional_derivatives_of_contained_line x v P hv).1
    (directional_derivatives_of_contained_line x w P hw).1 k hvk hwk hvw
  obtain ⟨c,d,he⟩ := Submodule.mem_span_pair.mp
    (hspan z (directional_derivatives_of_contained_line x z P hz).1)
  have hcd : c+d = 1 := by
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hvk,hwk,hzk,mul_one] using congrFun he k
  have hc : c ≠ 0 := by
    intro h
    have hd : d = 1 := by linarith only [h,hcd]
    exact hwz (by simpa only [h,hd,zero_smul,one_smul,zero_add] using he)
  have hd : d ≠ 0 := by
    intro h
    have hc' : c = 1 := by linarith only [h,hcd]
    exact hvz (by simpa only [hc',h,zero_smul,one_smul,add_zero] using he)
  exact flat_of_three_contained_lines P x v w c d hc hd hv hw (he.symm ▸ hz) hspan
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_surface_test (P : Poly3) (hP : Prime P) (hd : 1 < P.totalDegree) (k : Fin 3) :
    ∃ Q : Poly3, Q.totalDegree ≤ 3*P.totalDegree ∧ ¬ P ∣ Q ∧
      ∀ x : Fin 3 → ℝ, eval x P = 0 →
      ∀ v w z : Fin 3 → ℝ, v k = 1 → w k = 1 → z k = 1 → v ≠ w → v ≠ z → w ≠ z →
        (∀ t : ℝ, eval (fun i => x i+t*v i) P = 0) →
        (∀ t : ℝ, eval (fun i => x i+t*w i) P = 0) →
        (∀ t : ℝ, eval (fun i => x i+t*z i) P = 0) → eval x Q = 0 := by
  by_cases hreg : ∃ x u : Fin 3 → ℝ, eval x P = 0 ∧ eval x (directionalDerivative u P) ≠ 0
  · obtain ⟨x₀,u₀,hx₀,hu₀⟩ := hreg
    obtain ⟨v₀,hv₀,hU⟩ := exists_noncontained_tangent P hP hd x₀ u₀ hu₀
    refine ⟨directionalFlatTest P v₀ u₀,directionalFlatTest_totalDegree P v₀ u₀,
      not_dvd_directionalFlatTest P x₀ v₀ u₀ hU hx₀ hv₀ hu₀,?_⟩
    intro x _ v w z hvk hwk hzk hvw hvz hwz hv hw hz
    by_cases hregular : ∃ u : Fin 3 → ℝ, eval x (directionalDerivative u P) ≠ 0
    · obtain ⟨u,hu⟩ := hregular
      exact directionalFlatTest_eval_zero P x v₀ u₀
        (flat_of_three_graph_directions hu k hvk hwk hzk hvw hvz hwz hv hw hz)
    · push Not at hregular
      simp only [directionalFlatTest,map_add,map_sub,map_mul,hregular,zero_mul,sub_zero,add_zero]
  · obtain ⟨j,hj⟩ := exists_pderiv_ne_zero hP
    have hdeg := degree_pderiv_strict j hj
    have hdiv : ¬ P ∣ pderiv j P := by
      rintro ⟨q,hq⟩
      have hq₀ : q ≠ 0 := fun h => hj (by rw [hq,h,mul_zero])
      rw [hq,totalDegree_mul_of_isDomain hP.ne_zero hq₀] at hdeg
      omega
    refine ⟨pderiv j P,by omega,hdiv,?_⟩
    intro x hx _ _ _ _ _ _ _ _ _ _ _ _
    by_contra h
    apply hreg
    refine ⟨x,Pi.single j 1,hx,?_⟩
    rw [eval_directionalDerivative]
    simpa [Pi.single_apply,ite_mul,Pi.zero_apply] using h
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_graph_lines_on_rich_wall {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    (P : Poly3) (hP : Prime P) (hd : 1 < P.totalDegree)
    (hzero : ∀ i ∈ F, ∀ t, eval (slicePoint a b i t) P = 0)
    (S : Finset (Fin 3 → ℝ))
    (hrich : ∀ x ∈ S, 3 ≤ (F.filter fun i => slicePoint a b i (x k) = x).card) :
    ∃ E ⊆ F, E.card ≤ 3*P.totalDegree^2 ∧
      ∀ i ∈ F \ E, (S.filter fun x => slicePoint a b i (x k) = x).card ≤ 3*P.totalDegree := by
  classical
  obtain ⟨Q,hQ,hnot,hplane⟩ := rich_surface_test P hP hd k
  have htest (x : Fin 3 → ℝ) (hx : x ∈ S) : eval x Q = 0 := by
    let T := F.filter fun i => slicePoint a b i (x k) = x
    have hT : 2 < T.card := hrich x hx
    obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp hT
    have h₁ : i ∈ F := (Finset.mem_filter.mp hi).1
    have h₂ : j ∈ F := (Finset.mem_filter.mp hj).1
    have h₃ : l ∈ F := (Finset.mem_filter.mp hl).1
    have hDir : Set.InjOn b (T : Set ι) := by
      intro r hr s hs he
      obtain ⟨hr,hxr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs,hxs⟩ := Finset.mem_filter.mp hs
      apply hinj hr hs
      refine Prod.ext ?_ he
      funext c
      have e := congrFun (hxr.trans hxs.symm) c
      change a r c+x k*b r c = a s c+x k*b s c at e
      rw [he] at e
      exact add_right_cancel e
    have hshift (r : ι) (hr : r ∈ T) (t : ℝ) : eval (fun c => x c+t*b r c) P = 0 := by
      have hxr := (Finset.mem_filter.mp hr).2
      have hrf : r ∈ F := (Finset.mem_filter.mp hr).1
      have ee : (fun c => x c+t*b r c) = slicePoint a b r (x k+t) := by
        funext c
        have eh : a r c+x k*b r c = x c := congrFun hxr c
        change x c+t*b r c = a r c+(x k+t)*b r c
        rw [← eh]
        ring
      rw [ee]
      exact hzero r hrf (x k+t)
    exact hplane x (by simpa only [zero_mul,add_zero] using hshift i hi 0) (b i) (b j) (b l)
      (hb i h₁) (hb j h₂) (hb l h₃)
      (fun h => hij (hDir hi hj h)) (fun h => hil (hDir hi hl h)) (fun h => hjl (hDir hj hl h))
      (hshift i hi) (hshift j hj) (hshift l hl)
  let E := F.filter fun i => ∀ t : ℝ, eval (slicePoint a b i t) Q = 0
  have hEF : E ⊆ F := Finset.filter_subset ..
  have hE := common_graph_line_count k (fun i : E => a i) (fun i : E => b i)
    (fun i => ha i (hEF i.2)) (fun i => hb i (hEF i.2))
    (fun i j h => Subtype.ext (hinj (hEF i.2) (hEF j.2) h))
    P Q hP hnot (fun i t => ⟨hzero i (hEF i.2) t,(Finset.mem_filter.mp i.2).2 t⟩)
  rw [Fintype.card_coe] at hE
  refine ⟨E,hEF,hE.trans ((Nat.mul_le_mul_left _ hQ).trans_eq (by ring)),?_⟩
  intro i hi
  obtain ⟨hi,hout⟩ := Finset.mem_sdiff.mp hi
  rcases OMA.line_wall_dichotomy Q (a i) (b i) with hall|hbound
  · exact (hout (Finset.mem_filter.mpr ⟨hi,hall⟩)).elim
  · let V := S.filter (fun x => slicePoint a b i (x k) = x)
    have hV : Set.InjOn (fun x : Fin 3 → ℝ => x k) (V : Set (Fin 3 → ℝ)) := by
      intro x hx y hy he
      apply ((Finset.mem_filter.mp hx).2).symm.trans
      change x k = y k at he
      rw [he]
      exact (Finset.mem_filter.mp hy).2
    rw [← Finset.card_image_of_injOn hV]
    refine (hbound _ (fun t ht => ?_)).trans hQ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hV',hx'⟩ := Finset.mem_filter.mp hx
    change eval (slicePoint a b i (x k)) Q = 0
    exact (congrArg (fun y => eval y Q) hx').trans (htest x hV')
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def binaryQuadratic (a b c x y : ℝ) : ℝ := a*x^2+b*x*y+c*y^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def binaryCubic (r s t u x y : ℝ) : ℝ := r*x^3+s*x^2*y+t*x*y^2+u*y^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cubicLinearRemainder (a b c r s t : ℝ) : ℝ := a^2*t-a*c*r-a*b*s+b^2*r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cubicConstantRemainder (a b c r s u : ℝ) : ℝ := a^2*u-c*(a*s-b*r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_cubic_remainder_identity (a b c r s t u x y : ℝ) :
    a^2*binaryCubic r s t u x y-(a*r*x+(a*s-b*r)*y)*binaryQuadratic a b c x y =
      y^2*(cubicLinearRemainder a b c r s t*x+cubicConstantRemainder a b c r s u*y) := by
  unfold binaryQuadratic binaryCubic cubicLinearRemainder cubicConstantRemainder
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_remainders_of_two_common_roots
    (a b c r s t u x₁ y₁ x₂ y₂ : ℝ) (hne : x₁*y₂-x₂*y₁ ≠ 0)
    (hq₁ : binaryQuadratic a b c x₁ y₁ = 0) (hq₂ : binaryQuadratic a b c x₂ y₂ = 0)
    (hr₁ : binaryCubic r s t u x₁ y₁ = 0) (hr₂ : binaryCubic r s t u x₂ y₂ = 0) :
    a*cubicLinearRemainder a b c r s t = 0 ∧ a*cubicConstantRemainder a b c r s u = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  have hnonzeroY {x y : ℝ} (h : binaryQuadratic a b c x y = 0) (hz : x ≠ 0 ∨ y ≠ 0) : y ≠ 0 := by
    intro hy
    have hx : x ≠ 0 := hz.resolve_right (not_not.mpr hy)
    rw [hy] at h
    simp only [binaryQuadratic,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    exact mul_ne_zero ha (pow_ne_zero _ hx) h
  have hy₁ : y₁ ≠ 0 := hnonzeroY hq₁ (by
    by_contra! hz
    exact hne (by simp [hz.1,hz.2]))
  have hy₂ : y₂ ≠ 0 := hnonzeroY hq₂ (by
    by_contra! hz
    exact hne (by simp [hz.1,hz.2]))
  let A := cubicLinearRemainder a b c r s t
  let B := cubicConstantRemainder a b c r s u
  have hlinear {x y : ℝ} (hy : y ≠ 0) (hq : binaryQuadratic a b c x y = 0)
      (hr : binaryCubic r s t u x y = 0) : A*x+B*y = 0 := by
    have he := binary_cubic_remainder_identity a b c r s t u x y
    rw [hq,hr,mul_zero,mul_zero,sub_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hy)
  have h₁ := hlinear hy₁ hq₁ hr₁
  have h₂ := hlinear hy₂ hq₂ hr₂
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (show A*(x₁*y₂-x₂*y₁) = 0 from ?_)).resolve_right hne
    calc
      _ = (A*x₁+B*y₁)*y₂-(A*x₂+B*y₂)*y₁ := by ring
      _ = _ := by rw [h₁,h₂,zero_mul,zero_mul,sub_self]
  have hB : B = 0 := by
    rw [hA,zero_mul,zero_add] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right hy₁
  change a*A = 0 ∧ a*B = 0
  rw [hA,hB,mul_zero]
  exact ⟨rfl,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_cubic_zero_of_remainders (a b c r s t u x y : ℝ) (ha : a ≠ 0)
    (hq : binaryQuadratic a b c x y = 0)
    (hA : a*cubicLinearRemainder a b c r s t = 0)
    (hB : a*cubicConstantRemainder a b c r s u = 0) : binaryCubic r s t u x y = 0 := by
  have h := binary_cubic_remainder_identity a b c r s t u x y
  rw [hq,(mul_eq_zero.mp hA).resolve_left ha,(mul_eq_zero.mp hB).resolve_left ha] at h
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure WallFactors (P : MvPolynomial (Fin 3) ℝ) where
  components : Finset (MvPolynomial (Fin 3) ℝ)
  isPrime : ∀ q ∈ components, Prime q
  eq_of_dvd : ∀ q ∈ components, ∀ r ∈ components, q ∣ r → q = r
  degree_sum : ∑ q ∈ components, q.totalDegree ≤ P.totalDegree
  map_zero_iff {A : Type} [CommRing A] [IsDomain A]
    (f : MvPolynomial (Fin 3) ℝ →+* A) : f P = 0 ↔ ∃ q ∈ components, f q = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totalDegree_prod_eq_sum {s : Multiset (MvPolynomial (Fin 3) ℝ)}
    (h : ∀ q ∈ s, q ≠ 0) : s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    have hq := h q (Multiset.mem_cons_self ..)
    have hs : ∀ r ∈ s, r ≠ 0 := fun r hr => h r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain hq (by
        rw [Ne, Multiset.prod_eq_zero_iff]
        exact fun hz => hs 0 hz rfl), ih hs]
open UniqueFactorizationMonoid in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def wallFactors (P : MvPolynomial (Fin 3) ℝ) (hP : P ≠ 0) : WallFactors P := by
  classical
  letI : StrongNormalizationMonoid (MvPolynomial (Fin 3) ℝ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := normalizedFactors P
  have hunit : ∃ u : (MvPolynomial (Fin 3) ℝ)ˣ, s.prod * (u : MvPolynomial (Fin 3) ℝ) = P :=
    prod_normalizedFactors hP
  have hprime (q) (hq : q ∈ s) : Prime q := prime_of_normalized_factor q hq
  refine ⟨s.toFinset, fun q hq => hprime q (Multiset.mem_toFinset.mp hq), ?_, ?_, ?_⟩
  · intro q hq r hr h
    exact normalizedFactors_eq_of_dvd P q (Multiset.mem_toFinset.mp hq) r (Multiset.mem_toFinset.mp hr) h
  · obtain ⟨u, hu⟩ := hunit
    have hprod : s.prod ≠ 0 := fun h => hP (by rw [← hu, h, zero_mul])
    have hd : s.prod.totalDegree = P.totalDegree := by
      rw [← hu, totalDegree_mul_of_isDomain hprod u.ne_zero,
        (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2, add_zero]
    calc
      ∑ q ∈ s.toFinset, q.totalDegree = (s.dedup.map totalDegree).sum := rfl
      _ ≤ (s.map totalDegree).sum := by
        obtain ⟨t, ht⟩ := exists_add_of_le (Multiset.map_le_map (f := totalDegree) (Multiset.dedup_le s))
        rw [ht, Multiset.sum_add]
        exact Nat.le_add_right ..
      _ = s.prod.totalDegree := (totalDegree_prod_eq_sum (fun q hq => (hprime q hq).ne_zero)).symm
      _ = P.totalDegree := hd
  · intro A _ _ f
    obtain ⟨u, hu⟩ := hunit
    have hnu : f (u : MvPolynomial (Fin 3) ℝ) ≠ 0 := (u.isUnit.map f).ne_zero
    rw [← hu, map_mul, mul_eq_zero, or_iff_left hnu, map_multiset_prod, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, Multiset.mem_toFinset]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_one_affine_equation {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q.totalDegree = 1) :
    ∃ a b c d : ℝ, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
      ∀ x : Fin 3 → ℝ, eval x Q = a*x 0+b*x 1+c*x 2+d := by
  classical
  have hspan := homogeneousComponent_mem 1 Q
  rw [homogeneousSubmodule_one_eq_span_X] at hspan
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  let d := Q.coeff 0
  have hsum : C d + (∑ i : Fin 3, g i • (X i : MvPolynomial (Fin 3) ℝ)) = Q := by
    have h := sum_homogeneousComponent Q
    rw [hQ, Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero, ← hg] at h
    exact h
  refine ⟨g 0, g 1, g 2, d, ?_, ?_⟩
  · rintro ⟨ha, hb, hc, hd⟩
    have hz : g = 0 := by
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have hzero : Q = 0 := by
      rw [← hsum, hz, hd]
      simp
    rw [hzero, totalDegree_zero] at hQ
    omega
  · intro x
    rw [← hsum, map_add, eval_C, map_sum]
    simp only [smul_eq_C_mul, map_mul, eval_C, eval_X, Fin.sum_univ_three]
    ring
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_three_rich_partition_degree {C b s k : ℝ}
    (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s) (hk : 0 < k)
    (hst : s ≤ C/k^3*b^2+C/k*b) (hlinear : 2*C*b ≤ s*k) :
    ∃ d : ℕ, 1 ≤ d ∧ (2^30*C)*b^2 ≤ (d : ℝ)*(s*k^3) ∧
      (d : ℝ)*(s*k^3) ≤ 2*(2^30*C)*b^2 := by
  let η : ℝ := 2^30*C
  have hk3 : 0 < k^3 := pow_pos hk _
  have hden : 0 < s*k^3 := mul_pos hs hk3
  have hlin : (2*C*b)/k ≤ s := (div_le_iff₀ hk).mpr hlinear
  have hlin' : 2*(C/k*b) ≤ s := by
    convert hlin using 1
    ring
  have hst' : s ≤ 2*(C/k^3*b^2) := by linarith only [hst,hlin']
  have hcap : s*k^3 ≤ 2*C*b^2 := calc
    _ ≤ (2*(C/k^3*b^2))*k^3 := mul_le_mul_of_nonneg_right hst' hk3.le
    _ = _ := by field_simp
  have hη : 2*C ≤ η := by
    unfold η
    exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  let z := η*b^2/(s*k^3)
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    exact hcap.trans (mul_le_mul_of_nonneg_right hη (sq_nonneg b))
  let d := ⌈z⌉₊
  have hlo : z ≤ (d : ℝ) := Nat.le_ceil _
  have hhi : (d : ℝ) ≤ 2*z := by
    have h := Nat.ceil_lt_add_one (by linarith only [hz] : 0 ≤ z)
    linarith only [hz, h]
  refine ⟨d, Nat.cast_le.mp (by simpa only [Nat.cast_one] using hz.trans hlo), ?_, ?_⟩
  · exact (div_le_iff₀ hden).mp hlo
  · have h := mul_le_mul_of_nonneg_right hhi hden.le
    rwa [show 2*z*(s*k^3) = 2*η*b^2 by unfold z; field_simp] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_rich_partition_budget {C b s k d : ℝ}
    (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hlarge : (256*(2^30*C))*(Real.sqrt b)^3 ≤ s*k^2)
    (hdlo : (2^30*C)*b^2 ≤ d*(s*k^3))
    (hdhi : d*(s*k^3) ≤ 2*(2^30*C)*b^2) :
    (Real.sqrt (2*(C/k^3)*(s*60^3/d^3))+2*(C/k))*(b*(d+1)) ≤ s/8 ∧
      20*d*b/k ≤ s/8 ∧ 4*d^2 ≤ b/64 := by
  let η : ℝ := 2^30*C
  let A : ℝ := 256*η
  let w := Real.sqrt b
  have hη : 0 < η := by unfold η; positivity
  have hw : 0 < w := Real.sqrt_pos.2 hb
  have hw2 : w^2 = b := Real.sq_sqrt hb.le
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := by linarith
  have hA₁ : C ≤ A := by
    dsimp only [A,η]
    nlinarith only [hC]
  have hA₂ : 2 ≤ A := by
    dsimp only [A,η]
    nlinarith only [hC]
  change A*w^3 ≤ s*k^2 at hlarge
  change η*b^2 ≤ d*(s*k^3) at hdlo
  change d*(s*k^3) ≤ 2*η*b^2 at hdhi
  have hdk : 128*d*k ≤ w := by
    apply le_of_mul_le_mul_left (a := 2*η*w^3) _ (by positivity)
    calc
      _ = (A*w^3)*(d*k) := by dsimp only [A]; ring
      _ ≤ (s*k^2)*(d*k) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = d*(s*k^3) := by ring
      _ ≤ 2*η*b^2 := hdhi
      _ = _ := by rw [← hw2]; ring
  have hcharge : (128*A)*(d*b/k) ≤ s := by
    apply le_of_mul_le_mul_right (a := k^2) _ (pow_pos hk0 2)
    rw [show (128*A)*(d*b/k)*k^2 = A*b*(128*d*k) by field_simp]
    calc
      _ ≤ A*b*w := mul_le_mul_of_nonneg_left hdk (by positivity)
      _ = A*w^3 := by rw [← hw2]; ring
      _ ≤ _ := hlarge
  have hcharge16 : (64*C)*(d*b/k) ≤ s :=
    (mul_le_mul_of_nonneg_right (by linarith only [hA₁,hC] : 64*C ≤ 128*A) (by positivity)).trans hcharge
  have hcharge20 : 20*d*b/k ≤ s/8 := by
    have hh := (mul_le_mul_of_nonneg_right (by linarith only [hA₂] : 160 ≤ 128*A)
      (by positivity : 0 ≤ d*b/k)).trans hcharge
    apply (le_div_iff₀ (by norm_num : 0 < (8 : ℝ))).mpr
    convert hh using 1
    ring
  have hsize : 4*d^2 ≤ b/64 := by
    have hwd : 128*d ≤ w :=
      (le_mul_of_one_le_right (by positivity) hk).trans hdk
    have hsqd := pow_le_pow_left₀ (by positivity : 0 ≤ 128*d) hwd 2
    rw [hw2] at hsqd
    nlinarith only [hsqd, sq_nonneg d]
  let u := Real.sqrt (2*(C/k^3)*(s*60^3/d^3))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = 2*(C/k^3)*(s*60^3/d^3) :=
    Real.sq_sqrt (by positivity)
  have hu2' : u^2*k^3*d^3 = 2*C*s*60^3 := by
    rw [hu2]
    field_simp
  have hcoeff : 2048*C*60^3 ≤ η := by
    dsimp only [η]
    nlinarith only [hC]
  have hcell : 32*u*b*d ≤ s := by
    apply le_of_sq_le_sq _ hs.le
    apply le_of_mul_le_mul_right (a := k^3*d) _ (by positivity)
    calc
      _ = (1024*b^2)*(u^2*k^3*d^3) := by ring
      _ = (2048*C*60^3)*b^2*s := by rw [hu2']; ring
      _ ≤ η*b^2*s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg b)) hs.le
      _ ≤ d*(s*k^3)*s := mul_le_mul_of_nonneg_right hdlo hs.le
      _ = _ := by ring
  have hterm₁ : u*(b*(d+1)) ≤ s/16 := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hd] : d+1 ≤ 2*d)
      (mul_nonneg hu hb.le)
    nlinarith only [h, hcell]
  have hterm₂ : 2*(C/k)*(b*(d+1)) ≤ s/16 := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hd] : d+1 ≤ 2*d)
      (show 0 ≤ (2*(C/k))*b by positivity)
    have heq : ((2*(C/k))*b)*(2*d) = 4*C*(d*b/k) := by ring
    rw [heq] at h
    nlinarith only [h, hcharge16]
  refine ⟨?_,hcharge20,hsize⟩
  change (u+2*(C/k))*(b*(d+1)) ≤ s/8
  rw [add_mul]
  linarith only [hterm₁,hterm₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_rich_sparse_terms {b e k q N : ℝ}
    (hb : 0 ≤ b) (he : 0 ≤ e) (hk : 0 < k) (hq : k/2 ≤ q) (hN : 0 ≤ N)
    (heSmall : e ≤ b/64) :
    (Real.sqrt e)^3/q^2+e*N/q^3+e/q ≤
      ((Real.sqrt b)^3/k^2+b*N/k^3+b/k)/8 := by
  have hk' : 0 < k/2 := by positivity
  have hq' := hk'.trans_le hq
  have hroot : Real.sqrt e ≤ Real.sqrt b/8 := by
    apply le_of_sq_le_sq _ (by positivity)
    have h₁ := Real.sq_sqrt he
    have h₂ := Real.sq_sqrt hb
    nlinarith only [h₁,h₂,heSmall]
  have h₁ : (Real.sqrt e)^3/q^2 ≤ ((Real.sqrt b)^3/k^2)/8 := calc
    _ ≤ (Real.sqrt b/8)^3/q^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3) (by positivity)
    _ ≤ (Real.sqrt b/8)^3/(k/2)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hk'.le hq 2)
    _ = ((Real.sqrt b)^3/k^2)/128 := by ring
    _ ≤ _ := by
      have h : 0 ≤ (Real.sqrt b)^3/k^2 := by positivity
      linarith only [h]
  have h₂ : e*N/q^3 ≤ (b*N/k^3)/8 := calc
    _ ≤ (b/64)*N/q^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heSmall hN) (by positivity)
    _ ≤ (b/64)*N/(k/2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hk'.le hq 3)
    _ = _ := by ring
  have h₃ : e/q ≤ (b/k)/8 := calc
    _ ≤ (b/64)/q := div_le_div_of_nonneg_right heSmall hq'.le
    _ ≤ (b/64)/(k/2) := div_le_div_of_nonneg_left (by positivity) hk' hq
    _ = (b/k)/32 := by ring
    _ ≤ _ := by
      have h : 0 ≤ b/k := by positivity
      linarith only [h]
  linarith only [h₁,h₂,h₃]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_rich_plane_terms {C b k q N : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hk : 0 < k) (hq : k/2 ≤ q) (hN : 0 ≤ N) :
    C/q^3*N*b+C/q*b ≤ 8*C*((Real.sqrt b)^3/k^2+b*N/k^3+b/k) := by
  have hk' : 0 < k/2 := by positivity
  have h₁ : C/q^3*N*b ≤ 8*C*(b*N/k^3) := calc
    _ = (C*N*b)/q^3 := by ring
    _ ≤ (C*N*b)/(k/2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hk'.le hq 3)
    _ = _ := by ring
  have h₂ : C/q*b ≤ 8*C*(b/k) := calc
    _ = (C*b)/q := by ring
    _ ≤ (C*b)/(k/2) := div_le_div_of_nonneg_left (by positivity) hk' hq
    _ = 2*C*(b/k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)
  have h₃ : 0 ≤ 8*C*((Real.sqrt b)^3/k^2) := by positivity
  nlinarith only [h₁,h₂,h₃]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphIncident {ι : Type*} (k : Fin 3) (a b : ι → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : ι) : Prop :=
  (fun j => a i j + x k * b i j) = x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def wallLines {ι : Type*} (F : Finset ι) (a b : ι → Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) : Finset ι :=
  F.filter fun i => restrictLine (a i) (b i) P = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_wallLines_iff {ι : Type*} {F : Finset ι} {a b : ι → Fin 3 → ℝ}
    {P : MvPolynomial (Fin 3) ℝ} {i : ι} :
    i ∈ wallLines F a b P ↔ i ∈ F ∧ ∀ t : ℝ, eval (fun j => a i j+t*b i j) P = 0 := by
  classical
  simp only [wallLines, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h t
    rw [← eval_restrictLine, h, Polynomial.eval_zero]
  · intro h
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t _
    exact (eval_restrictLine _ _ _ t).trans (h t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_transverse_bound {ι : Type*} (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (i : ι) (hnot : restrictLine (a i) (b i) P ≠ 0)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0) :
    (S.filter fun x => graphIncident k a b x i).card ≤ P.totalDegree := by
  classical
  let T := S.filter fun x => graphIncident k a b x i
  let Z := T.image fun x => x k
  have hinj : Set.InjOn (fun x : Fin 3 → ℝ => x k) T := by
    intro x hx y hy he
    have hx' : (fun j => a i j+x k*b i j) = x := (Finset.mem_filter.mp hx).2
    have hy' : (fun j => a i j+y k*b i j) = y := (Finset.mem_filter.mp hy).2
    exact hx'.symm.trans (by simpa only [he] using hy')
  change T.card ≤ P.totalDegree
  rw [← Finset.card_image_of_injOn hinj]
  rcases OMA.line_wall_dichotomy P (a i) (b i) with hall | hbound
  · exact (hnot ((Finset.mem_filter.mp
        (mem_wallLines_iff.mpr ⟨Finset.mem_singleton_self i, hall⟩ :
          i ∈ wallLines {i} a b P)).2)).elim
  · apply hbound
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have he : (fun j => a i j+x k*b i j) = x := (Finset.mem_filter.mp hx).2
    exact (congrArg (fun y => eval y P) he).trans (hz x (Finset.mem_filter.mp hx).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallLines_biUnion_factors {ι : Type*} (F : Finset ι) (a b : ι → Fin 3 → ℝ)
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) :
    wallLines F a b P = W.components.biUnion (wallLines F a b) := by
  classical
  ext i
  simp only [wallLines, Finset.mem_filter, Finset.mem_biUnion, W.map_zero_iff]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sharedWallLines {ι : Type*} (F : Finset ι) (a b : ι → Fin 3 → ℝ)
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) : Finset ι :=
  W.components.biUnion fun q => (W.components.erase q).biUnion fun r =>
    wallLines F a b q ∩ wallLines F a b r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_sharedWallLines_iff {ι : Type*} {F : Finset ι} {a b : ι → Fin 3 → ℝ}
    {P : MvPolynomial (Fin 3) ℝ} {W : WallFactors P} {i : ι} :
    i ∈ sharedWallLines F a b W ↔
      ∃ q ∈ W.components, ∃ r ∈ W.components, r ≠ q ∧
        i ∈ wallLines F a b q ∧ i ∈ wallLines F a b r := by
  classical
  simp only [sharedWallLines, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
  exact ⟨fun ⟨q,hq,r,⟨hn,hr⟩,hi,hj⟩ => ⟨q,hq,r,hr,hn,hi,hj⟩,
    fun ⟨q,hq,r,hr,hn,hi,hj⟩ => ⟨q,hq,r,⟨hn,hr⟩,hi,hj⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharedWallLines_card {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i, b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) :
    (sharedWallLines F a b W).card ≤ P.totalDegree^2 := by
  classical
  have hqr (q) (hq : q ∈ W.components) (r) (hr : r ∈ W.components.erase q) :
      (wallLines F a b q ∩ wallLines F a b r).card ≤ q.totalDegree*r.totalDegree := by
    have hr' := Finset.mem_erase.mp hr
    let I := wallLines F a b q ∩ wallLines F a b r
    have hI (i : I) : i.val ∈ F :=
      (mem_wallLines_iff.mp (Finset.mem_inter.mp i.property).1).1
    have hcount := common_graph_line_count k (fun i : I => a i) (fun i : I => b i)
      (fun i => ha i (hI i)) (fun i => hb i (hI i))
      (fun i j eq => Subtype.ext (hinj (hI i) (hI j) eq))
      q r (W.isPrime q hq) (fun hd => hr'.1 ((W.eq_of_dvd q hq r hr'.2 hd).symm))
      (fun i t => ⟨(mem_wallLines_iff.mp (Finset.mem_inter.mp i.property).1).2 t,
        (mem_wallLines_iff.mp (Finset.mem_inter.mp i.property).2).2 t⟩)
    simpa [I] using hcount
  unfold sharedWallLines
  calc
    _ ≤ ∑ q ∈ W.components, ((W.components.erase q).biUnion fun r =>
          wallLines F a b q ∩ wallLines F a b r).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ W.components, ∑ r ∈ W.components, q.totalDegree*r.totalDegree := by
      refine Finset.sum_le_sum fun q hq => le_trans Finset.card_biUnion_le ?_
      exact (Finset.sum_le_sum (hqr q hq)).trans
        (Finset.sum_le_sum_of_subset (Finset.erase_subset ..))
    _ = (∑ q ∈ W.components, q.totalDegree)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
    _ ≤ _ := Nat.pow_le_pow_left W.degree_sum 2
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def onTwoWallFactors {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) (x : Fin 3 → ℝ) : Prop :=
  ∃ q ∈ W.components, ∃ r ∈ W.components, r ≠ q ∧ eval x q = 0 ∧ eval x r = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_card_filter_flip {α β : Type*} (S : Finset α) (F : Finset β) (I : α → β → Prop) :
    (∑ x ∈ S, (F.filter (I x)).card) = ∑ i ∈ F, (S.filter fun x => I x i).card := by
  classical
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_cross_factor_bound {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (i : ι) (hi : i ∈ wallLines F a b P) (hne : i ∉ sharedWallLines F a b W)
    (S : Finset (Fin 3 → ℝ)) :
    (S.filter fun x => onTwoWallFactors W x ∧ graphIncident k a b x i).card ≤ P.totalDegree := by
  classical
  rw [wallLines_biUnion_factors F a b W] at hi
  obtain ⟨q, hq, hiq⟩ := Finset.mem_biUnion.mp hi
  let Z (r : MvPolynomial (Fin 3) ℝ) := S.filter fun x => eval x r = 0
  let V (r : MvPolynomial (Fin 3) ℝ) := (Z r).filter fun x => graphIncident k a b x i
  have hsubset : (S.filter fun x => onTwoWallFactors W x ∧ graphIncident k a b x i) ⊆
      (W.components.erase q).biUnion V := by
    intro x hx
    obtain ⟨hxS, ⟨r, hr, s, hs, hsr, hrx, hsx⟩, hinc⟩ := Finset.mem_filter.mp hx
    by_cases he : r = q
    · subst r
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hsr, hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, hsx⟩, hinc⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨he, hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, hrx⟩, hinc⟩⟩
  calc
    _ ≤ ((W.components.erase q).biUnion V).card := Finset.card_le_card hsubset
    _ ≤ ∑ r ∈ W.components.erase q, (V r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ W.components.erase q, r.totalDegree := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_erase.mp hr
      have hnot : restrictLine (a i) (b i) r ≠ 0 := by
        intro hz
        apply hne
        refine mem_sharedWallLines_iff.mpr ⟨q, hq, r, hr'.2, hr'.1, hiq, ?_⟩
        exact Finset.mem_filter.mpr ⟨(mem_wallLines_iff.mp hiq).1, hz⟩
      exact graph_wall_transverse_bound k a b r i hnot (Z r) fun _ hx =>
        (Finset.mem_filter.mp hx).2
    _ ≤ ∑ r ∈ W.components, r.totalDegree :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
    _ ≤ P.totalDegree := W.degree_sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_transverse_sum {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0) :
    (∑ x ∈ S, ((F \ wallLines F a b P).filter (graphIncident k a b x)).card) ≤
       P.totalDegree*F.card := by
  classical
  let G := F \ wallLines F a b P
  change (∑ x ∈ S, (G.filter (graphIncident k a b x)).card) ≤ _
  rw [sum_card_filter_flip]
  calc
    _ ≤ ∑ i ∈ G, P.totalDegree := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Finset.mem_sdiff.mp hi
      have hnot : restrictLine (a i) (b i) P ≠ 0 :=
        fun hz' => h.2 (Finset.mem_filter.mpr ⟨h.1, hz'⟩)
      exact graph_wall_transverse_bound k a b P i hnot S hz
    _ = P.totalDegree*G.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.sdiff_subset ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_cross_factor_sum {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ}
    (W : WallFactors P) (S : Finset (Fin 3 → ℝ)) :
    (∑ x ∈ S.filter (onTwoWallFactors W),
       ((wallLines F a b P \ sharedWallLines F a b W).filter (graphIncident k a b x)).card) ≤
      P.totalDegree*F.card := by
  classical
  let G := wallLines F a b P \ sharedWallLines F a b W
  change (∑ x ∈ S.filter (onTwoWallFactors W), (G.filter (graphIncident k a b x)).card) ≤ _
  rw [sum_card_filter_flip]
  calc
    _ ≤ ∑ i ∈ G, P.totalDegree := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Finset.mem_sdiff.mp hi
      simpa only [Finset.filter_filter] using graph_wall_cross_factor_bound F k a b W i h.1 h.2 S
    _ = P.totalDegree*G.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card
      ((Finset.sdiff_subset (s := wallLines F a b P)).trans (Finset.filter_subset _ _)))
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def graphDegree {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℕ :=
  (F.filter (graphIncident k a b x)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphDegree_le_of_subset {ι : Type*} {F G : Finset ι}
    (h : F ⊆ G) (k : Fin 3) (a b : ι → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    graphDegree F k a b x ≤ graphDegree G k a b x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphDegree_split {ι : Type*} (F G : Finset ι) (hG : G ⊆ F)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    graphDegree F k a b x = graphDegree G k a b x + graphDegree (F \ G) k a b x := by
  classical
  unfold graphDegree
  have hU : G.filter (graphIncident k a b x) ∪ (F \ G).filter (graphIncident k a b x) =
      F.filter (graphIncident k a b x) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun hi => hi.elim (fun h => ⟨hG h.1, h.2⟩) (fun h => ⟨h.1.1, h.2⟩),
      fun hi => if h : i ∈ G then Or.inl ⟨h, hi.2⟩ else Or.inr ⟨⟨hi.1, h⟩, hi.2⟩⟩
  rw [← hU, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonlinearWallExceptions {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P) (S : Finset (Fin 3 → ℝ)) :
    ∃ E : MvPolynomial (Fin 3) ℝ → Finset ι,
      (∀ q, E q ⊆ wallLines F a b q) ∧
      ∀ q ∈ W.components, 1 < q.totalDegree →
        (E q).card ≤ 3*q.totalDegree^2 ∧
        (∑ x ∈ S.filter (fun x => 3 ≤ graphDegree (wallLines F a b q) k a b x),
          graphDegree (wallLines F a b q \ E q) k a b x) ≤ 3*q.totalDegree*F.card := by
  classical
  have hex (q : MvPolynomial (Fin 3) ℝ) :
      ∃ E ⊆ wallLines F a b q,
        q ∈ W.components → 1 < q.totalDegree →
          E.card ≤ 3*q.totalDegree^2 ∧
          (∑ x ∈ S.filter (fun x => 3 ≤ graphDegree (wallLines F a b q) k a b x),
            graphDegree (wallLines F a b q \ E) k a b x) ≤ 3*q.totalDegree*F.card := by
    by_cases hq : q ∈ W.components
    · by_cases hd : 1 < q.totalDegree
      · let G := wallLines F a b q
        let T := S.filter fun x => 3 ≤ graphDegree G k a b x
        have hG : G ⊆ F := Finset.filter_subset ..
        obtain ⟨E, hE, hsize, htouch⟩ := exceptional_graph_lines_on_rich_wall G k a b
          (fun i hi => ha i (hG hi)) (fun i hi => hb i (hG hi))
          (fun i hi j hj h => hinj (hG hi) (hG hj) h) q (W.isPrime q hq) hd
          (fun _ hi => (mem_wallLines_iff.mp hi).2) T
          (fun _ hx => by
            refine (Finset.mem_filter.mp hx).2.trans (Finset.card_le_card ?_)
            intro i hi
            obtain ⟨hiF, hiX⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hiF, hiX⟩)
        refine ⟨E, hE, fun _ _ => ⟨hsize, ?_⟩⟩
        change (∑ x ∈ T, ((G \ E).filter (graphIncident k a b x)).card) ≤ _
        rw [sum_card_filter_flip]
        calc
          _ ≤ ∑ i ∈ G \ E, 3*q.totalDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine (Finset.card_le_card ?_).trans (htouch i hi)
            intro x hx
            obtain ⟨hxT, hxI⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxT, hxI⟩
          _ = 3*q.totalDegree*(G \ E).card := by simp [Nat.mul_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.sdiff_subset.trans hG))
      · exact ⟨∅, Finset.empty_subset _, fun _ h => False.elim (hd h)⟩
    · exact ⟨∅, Finset.empty_subset _, fun h _ => False.elim (hq h)⟩
  choose E hsub hprop using hex
  exact ⟨E,hsub,hprop⟩
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_wall_degree_pos {q : MvPolynomial (Fin 3) ℝ} (hq : Prime q) :
    0 < q.totalDegree := by
  by_contra! hz
  have hq' := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact hq.ne_zero (by rw [hq', h, C_0])
  exact hq.not_isUnit (hq'.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallLines_subset_whole {ι : Type*} (F : Finset ι)
    (a b : ι → Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    {q : MvPolynomial (Fin 3) ℝ} (hq : q ∈ W.components) :
    wallLines F a b q ⊆ wallLines F a b P := by
  classical
  intro i hi
  rw [wallLines_biUnion_factors F a b W]
  exact Finset.mem_biUnion.mpr ⟨q,hq,hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_eq_zero_of_incident_wallLine {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) {q : MvPolynomial (Fin 3) ℝ}
    {i : ι} (hi : i ∈ wallLines F a b q) {x : Fin 3 → ℝ} (hx : graphIncident k a b x i) :
    eval x q = 0 := by
  exact (congrArg (fun y => eval y q) hx).symm.trans ((mem_wallLines_iff.mp hi).2 (x k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_rich_reduction {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0)
    (j : ℕ) (hj : 3 ≤ j) (hrich : ∀ x ∈ S, j ≤ graphDegree F k a b x) :
    ∃ E ⊆ F, E.card ≤ 4*P.totalDegree^2 ∧
      ∃ B ⊆ S, B.card*j ≤ 20*P.totalDegree*F.card ∧ ∀ x ∈ S \ B,
        j-j/4 ≤ graphDegree E k a b x ∨
        ∃ q ∈ W.components, q.totalDegree = 1 ∧
          j-j/4 ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x := by
  classical
  obtain ⟨V, hVsub, hV⟩ := nonlinearWallExceptions F k a b ha hb hinj W S
  let L := P.totalDegree
  let G := wallLines F a b P
  let H := sharedWallLines F a b W
  let U := W.components.filter fun q => 1 < q.totalDegree
  let E := H ∪ U.biUnion V
  have hGF : G ⊆ F := Finset.filter_subset ..
  have hHG : H ⊆ G := by
    intro i hi
    obtain ⟨q,hq,_,_,_,hqi,_⟩ := mem_sharedWallLines_iff.mp hi
    exact wallLines_subset_whole F a b W hq hqi
  have hE : E ⊆ F := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hGF (hHG h)
    · obtain ⟨q,_,hqi⟩ := Finset.mem_biUnion.mp h
      exact Finset.filter_subset _ _ (hVsub q hqi)
  have hU : U ⊆ W.components := Finset.filter_subset ..
  have hdeg : (∑ q ∈ U, q.totalDegree) ≤ L :=
    (Finset.sum_le_sum_of_subset hU).trans W.degree_sum
  have hVcard : (U.biUnion V).card ≤ 3*L^2 := by
    calc
      _ ≤ ∑ q ∈ U, (V q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ U, q.totalDegree*(3*L) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq', hqd⟩ := Finset.mem_filter.mp hq
        have hqL : q.totalDegree ≤ L := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans hdeg
        calc
          _ ≤ 3*q.totalDegree^2 := (hV q hq' hqd).1
          _ = q.totalDegree*(3*q.totalDegree) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hqL)
      _ = (∑ q ∈ U, q.totalDegree)*(3*L) := (Finset.sum_mul ..).symm
      _ ≤ L*(3*L) := Nat.mul_le_mul_right _ hdeg
      _ = _ := by ring
  have hEcard : E.card ≤ 4*L^2 := by
    have h := sharedWallLines_card F k a b ha hb hinj W
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add h hVcard).trans_eq (by ring))
  let d₁ (x : Fin 3 → ℝ) := graphDegree (F \ G) k a b x
  let d₂ (x : Fin 3 → ℝ) := if onTwoWallFactors W x then graphDegree (G \ H) k a b x else 0
  let d₃ (x : Fin 3 → ℝ) := ∑ q ∈ U,
    if 3 ≤ graphDegree (wallLines F a b q) k a b x then
      graphDegree (wallLines F a b q \ V q) k a b x else 0
  let B := S.filter fun x => j ≤ 4*(d₁ x+d₂ x+d₃ x)
  have h₁ : ∑ x ∈ S, d₁ x ≤ L*F.card := graph_wall_transverse_sum F k a b P S hz
  have h₂ : ∑ x ∈ S, d₂ x ≤ L*F.card := by
    change (∑ x ∈ S, if onTwoWallFactors W x then graphDegree (G \ H) k a b x else 0) ≤ _
    rw [← Finset.sum_filter]
    exact graph_wall_cross_factor_sum F k a b W S
  have h₃ : ∑ x ∈ S, d₃ x ≤ 3*L*F.card := by
    unfold d₃
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ q ∈ U, q.totalDegree*(3*F.card) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq', hqd⟩ := Finset.mem_filter.mp hq
        rw [← Finset.sum_filter]
        exact (hV q hq' hqd).2.trans_eq (by ring)
      _ = (∑ q ∈ U, q.totalDegree)*(3*F.card) := (Finset.sum_mul ..).symm
      _ ≤ L*(3*F.card) := Nat.mul_le_mul_right _ hdeg
      _ = _ := by ring
  have hB : B.card*j ≤ 20*L*F.card := by
    calc
      _ = ∑ _ ∈ B, j := by simp
      _ ≤ ∑ x ∈ B, 4*(d₁ x+d₂ x+d₃ x) :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ S, 4*(d₁ x+d₂ x+d₃ x) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ = 4*((∑ x ∈ S, d₁ x)+(∑ x ∈ S,d₂ x)+(∑ x ∈ S,d₃ x)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)).trans_eq (by ring)
  refine ⟨E,hE,hEcard,B,Finset.filter_subset ..,hB,?_⟩
  intro x hx
  obtain ⟨hxS,hxB⟩ := Finset.mem_sdiff.mp hx
  have hbad : 4*(d₁ x+d₂ x+d₃ x) < j :=
    lt_of_not_ge fun hh => hxB (Finset.mem_filter.mpr ⟨hxS,hh⟩)
  have hF := (hrich x hxS).trans_eq (graphDegree_split F G hGF k a b x)
  change j ≤ graphDegree G k a b x + d₁ x at hF
  have hGrich : j-j/4 ≤ graphDegree G k a b x := by omega
  by_cases hcross : onTwoWallFactors W x
  · have hsplit := graphDegree_split G H hHG k a b x
    have he : d₂ x = graphDegree (G \ H) k a b x := by simp [d₂,hcross]
    have hHE : H ⊆ E := Finset.subset_union_left
    exact Or.inl ((show j-j/4 ≤ graphDegree H k a b x by omega).trans
      (graphDegree_le_of_subset hHE k a b x))
  · have hne : (G.filter (graphIncident k a b x)).Nonempty :=
      Finset.card_pos.mp (show 0 < graphDegree G k a b x by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨hiG, hix⟩ := Finset.mem_filter.mp hi
    change i ∈ wallLines F a b P at hiG
    rw [wallLines_biUnion_factors F a b W] at hiG
    obtain ⟨q,hq,hqi⟩ := Finset.mem_biUnion.mp hiG
    have hqx := eval_eq_zero_of_incident_wallLine F k a b hqi hix
    have hdegEq : graphDegree G k a b x = graphDegree (wallLines F a b q) k a b x := by
      unfold graphDegree
      congr 1
      apply Finset.Subset.antisymm
      · intro l hl
        obtain ⟨hlG, hlx⟩ := Finset.mem_filter.mp hl
        change l ∈ wallLines F a b P at hlG
        rw [wallLines_biUnion_factors F a b W] at hlG
        obtain ⟨r,hr,hrl⟩ := Finset.mem_biUnion.mp hlG
        have he : r = q := by
          by_contra hh
          exact hcross ⟨q, hq, r, hr, hh, hqx, eval_eq_zero_of_incident_wallLine F k a b hrl hlx⟩
        exact Finset.mem_filter.mpr ⟨he ▸ hrl,hlx⟩
      · exact Finset.filter_subset_filter _ (wallLines_subset_whole F a b W hq)
    by_cases hqd : q.totalDegree = 1
    · have heq : graphDegree (wallLines F a b q) k a b x =
          graphDegree (wallLines F a b q \ H) k a b x := by
        unfold graphDegree
        congr 1
        apply Finset.Subset.antisymm
        · intro l hl
          obtain ⟨hlq, hlx⟩ := Finset.mem_filter.mp hl
          have hn : l ∉ H := by
            intro h
            obtain ⟨p,hp,r,hr,hn,hlp,hlr⟩ := mem_sharedWallLines_iff.mp h
            exact hcross ⟨p,hp,r,hr,hn,eval_eq_zero_of_incident_wallLine F k a b hlp hlx,
              eval_eq_zero_of_incident_wallLine F k a b hlr hlx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hlq,hn⟩,hlx⟩
        · exact Finset.filter_subset_filter _ (Finset.sdiff_subset ..)
      exact Or.inr ⟨q, hq, hqd, hGrich.trans_eq (hdegEq.trans heq)⟩
    · have hqU : q ∈ U := by
        refine Finset.mem_filter.mpr ⟨hq,?_⟩
        have hh := prime_wall_degree_pos (W.isPrime q hq)
        omega
      have hEd : V q ⊆ E :=
        fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hqU,hi⟩)
      have hq3 : 3 ≤ graphDegree (wallLines F a b q) k a b x := by omega
      have hqcost : graphDegree (wallLines F a b q \ V q) k a b x ≤ d₃ x := by
        unfold d₃
        have hsum := Finset.single_le_sum (f := fun r => if 3 ≤ graphDegree (wallLines F a b r) k a b x
          then graphDegree (wallLines F a b r \ V r) k a b x else 0) (fun _ _ => Nat.zero_le _) hqU
        rwa [ite_eq_left hq3] at hsum
      have hsplit := graphDegree_split (wallLines F a b q) (V q) (hVsub q) k a b x
      exact Or.inl ((show j-j/4 ≤ graphDegree (V q) k a b x by omega).trans
        (graphDegree_le_of_subset hEd k a b x))
end Diameter100.AlgebraicGeometry

