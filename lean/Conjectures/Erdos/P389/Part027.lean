import Conjectures.Erdos.P389.Part026


                
section
open Filter Finset Topology

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_n (T P X : ℕ) := Nat.log 2 (Nat.log P (X^2) / T) + 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_D (T P X : ℕ) := T * 2^(e396_lift_n T P X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_length {T P X : ℕ} (ht : 0 < T) (hp : 1 < P)
    (hx : P^T ≤ X) (hz : 8 ≤ Nat.log 2 X) :
    let n := e396_lift_n T P X
    let D := e396_lift_D T P X
    T ≤ D ∧ n+1 ≤ D ∧ X^2 < P^D ∧ P^D ≤ X^4 ∧ D ≤ (Nat.log 2 X)^2 := by
  intro n D
  let y := Nat.log P (X^2)
  have hy : T ≤ y := Nat.le_log_of_pow_le hp (hx.trans (Nat.le_self_pow (by decide) _))
  have hy0 : 1 ≤ y/T := (Nat.one_le_div_iff ht).mpr hy
  have hn : y/T < 2^n := Nat.lt_pow_succ_log_self (by decide) _
  have hn' : 2^n ≤ y/T*2 := by
    unfold n e396_lift_n
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega : y/T ≠ 0))
  have hd : y < D := by
    have := (Nat.div_lt_iff_lt_mul ht).mp hn
    rw [mul_comm] at this
    exact this
  have hd' : D ≤ y*2 := by
    refine (Nat.mul_le_mul_left T hn').trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le y T)
  have hpl := Nat.lt_pow_of_log_lt hp hd
  have hX : 0 < X := (pow_pos (by omega : 0 < P) _).trans_le hx
  have hpu : P^D ≤ X^4 := by
    refine (Nat.pow_le_pow_right (by omega : 0 < P) hd').trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self P (by positivity : X^2 ≠ 0)) 2
      |>.trans_eq (by ring)
  refine ⟨hy.trans hd.le,Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ ht),hpl,hpu,?_⟩
  have h₂ : 2^D < 2^((Nat.log 2 X+1)*4) := by
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left (show 2 ≤ P from hp) D).trans hpu).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) X) (by decide))
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h₂.le).trans (by nlinarith)

variable {w : E396Window} {F : w.A} {H P : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                       
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_growth (hQ : w.StableBand F H P Q) (C : ℕ) :
    ∀ᶠ X in w.base, let Z := Nat.log 2 X
      C ≤ Z ∧ 2 ≤ Z ∧ Z^C ≤ P X ∧ Z^C ≤ (Q X).card ∧
      (Q X).card ≤ 2*P X ∧ P X ≤ (Q X).card * Z^10 ∧ P X^C ≤ H X ∧
      ∀ p ∈ Q X, p.Prime ∧ P X ≤ p ∧ p ≤ 2*P X := by
  obtain ⟨k,hk,h⟩ := hQ.good
  filter_upwards [h,hk.eventually_ge_atTop (C+10),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop (C+2))] with X hX hkX hZ
  let Z := Nat.log 2 X
  have hd : 0 < Z := by unfold Z; omega
  have hr : Z^(C+10) ≤ P X :=
    (Nat.pow_le_pow_right hd (by omega : C + 10 ≤ k X+1)).trans hX.low
  have hr' : Z^C ≤ P X := (Nat.pow_le_pow_right hd (by omega : C ≤ C+10)).trans hr
  have hm : Z^C ≤ (Q X).card := by
    rw [pow_add] at hr
    exact Nat.le_of_mul_le_mul_right (hr.trans hX.many) (by positivity)
  have hp : ∀ p ∈ Q X, p.Prime ∧ P X ≤ p ∧ p ≤ 2*P X := by
    intro p hp
    refine ⟨hX.prime p hp,hX.level p hp,?_⟩
    have hu : 0 < Z^4 := by positivity
    apply Nat.le_of_mul_le_mul_right _ hu
    refine (hX.close p hp).trans ?_
    rw [mul_comm 2 (P X),mul_assoc]
    exact Nat.mul_le_mul_left _ (by change Z^4+1 ≤ 2*Z^4; omega)
  have hm' : (Q X).card ≤ 2*P X := by
    have hh : Q X ⊆ Icc 1 (2 * P X) :=
      fun p h => mem_Icc.mpr ⟨(hp p h).1.pos,(hp p h).2.2⟩
    simpa [Nat.card_Icc] using card_le_card hh
  have hs : P X^C ≤ H X := (Nat.pow_le_pow_right
    ((pow_pos hd (C+10)).trans_le hr) (by omega : C ≤ k X + 4)).trans hX.power
  exact ⟨by omega,by omega,hr',hm,hm',hX.many,hs,hp⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_length (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 0 < T) :
    ∀ᶠ X in w.base, let Z := Nat.log 2 X
      let n := e396_lift_n T (P X) X
      let D := e396_lift_D T (P X) X
      T ≤ D ∧ n+1 ≤ D ∧ X^2 < P X^D ∧ P X^D ≤ X^4 ∧ D ≤ Z^2 := by
  filter_upwards [hQ.lift_growth T,hH.2,w.cofinal (e396_tendsto_log.eventually_ge_atTop 8)]
    with X hg hh hZ
  obtain ⟨_,hz,hp,_,_,_,hp',_⟩ := hg
  exact e396_lift_length hT (hz.trans ((Nat.le_self_pow hT.ne' _).trans hp))
    (hp'.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hh)) hZ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_bounds (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 10000 ≤ T)
    {σ α c : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hc : 0 < c)
    (hα' : α ≤ 1/100000000) (hchunk : 4*e396_lift_eta σ T ≤ c/2)
    (hcoupling : 4*Real.sqrt (2*σ) ≤ α) :
    ∀ᶠ X in w.base, let Z := Nat.log 2 X
      let M := (Q X).card
      let D := e396_lift_D T (P X) X
      T ≤ D ∧ X^2 < P X^D ∧ P X^D ≤ X^4 ∧ D ≤ Z^2 ∧ 
      ∀ J : ℕ, 0 < J →
      (∀ C : ℕ → ℕ, (∀ t, T ≤ t → t ≤ D → (C t)^2048 ≤ M^t) →
        E396LiftBounds M J T (Z^4) D C e396_lift_a e396_lift_b σ α c (e396_lift_eps Z)) ∧
      (∀ V : ℕ, V ≤ X^2 →
        (V:ℝ)*(D.factorial:ℝ)^2*(J:ℝ)^D < 2*e396_lift_eta σ D*(M*M*J:ℝ)^D) := by
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  filter_upwards [hQ.lift_growth (14*2048),hQ.lift_length hH T (by omega),
    ht.eventually_ge_atTop (72/c), ht.eventually_ge_atTop (64/α^2),
    ht.eventually_ge_atTop (2*Real.exp (3*σ)),ht.eventually_ge_atTop (Real.exp σ),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop 17)]
    with X hg hL hc' hαZ he he' hZ
  obtain ⟨_,_,_,hm,_,hp,_,_⟩ := hg
  obtain ⟨hD,_,hx,hx',hd⟩ := hL
  have hz : 0 < Nat.log 2 X := by omega
  have hM : 0 < (Q X).card := lt_of_lt_of_le (by positivity) hm
  refine ⟨hD,hx,hx',hd,fun J hJ => ⟨fun C hC => ?_,fun V hv => ?_⟩⟩
  · exact e396_lift_numeric hZ hD hd hT hJ hσ hα hc
      (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hc') hα'
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < α^2)).mp hαZ)
      he hchunk hcoupling hm hC
  · exact e396_lift_terminal hv hx.le hd hp he'
      (e396_lift_pow_lower hz hm 15 (by decide)) hM hJ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_error (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 0 < T) :
    Tendsto (fun X => ((e396_lift_n T (P X) X : ℝ)+1) * e396_lift_eps (Nat.log 2 X))
      w.base (𝓝 0) := by
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  apply squeeze_zero' _ _ ht.inv_tendsto_atTop
  · exact Eventually.of_forall (fun X => by unfold e396_lift_eps; positivity)
  filter_upwards [hQ.lift_length hH T hT,ht.eventually_gt_atTop 0] with X hL hZ
  obtain ⟨_,hn,_,_,hd⟩ := hL
  have hh : (e396_lift_n T (P X) X : ℝ)+1 ≤ (Nat.log 2 X : ℝ)^2 := by
    exact_mod_cast hn.trans hd
  refine (mul_le_mul_of_nonneg_right hh (by unfold e396_lift_eps; positivity)).trans_eq ?_
  unfold e396_lift_eps
  change _ = (Nat.log 2 X : ℝ)⁻¹
  field_simp


                                                                      
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_chunk_exists {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ σ : ℝ, 0 < σ ∧ 4*Real.sqrt (2*σ) ≤ α ∧
      ∀ᶠ T : ℕ in atTop, 10000 ≤ T ∧ 4*e396_lift_eta σ T ≤ (δ/(4*T+2))/2 := by
  let σ := α^2/32
  have hσ : 0 < σ := by unfold σ; positivity
  refine ⟨σ,hσ,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ (by norm_num),Real.sqrt_le_iff]
    exact ⟨by positivity,by unfold σ; linarith⟩
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (Real.one_lt_exp_iff.mpr hσ)
  filter_upwards [eventually_ge_atTop 10000,
    h.eventually (gt_mem_nhds (by positivity : 0 < δ/48))] with T ht hh
  refine ⟨ht,?_⟩
  change (T:ℝ)^1 / (Real.exp σ)^T < δ/48 at hh
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity),e396_lift_eta,neg_mul,
    Real.exp_neg,mul_comm σ _,Real.exp_nat_mul]
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  field_simp at hh ⊢
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_cost_pow {Z r m t c k : ℕ} (hm : Z^(r*k) ≤ m)
    (hc : c ≤ Z^(r*t)) : c^k ≤ m^t := by
  refine (Nat.pow_le_pow_left hc _).trans ?_
  rw [pow_mul _ r t,← pow_mul _ t,mul_comm t,pow_mul,← pow_mul _ r]
  exact Nat.pow_le_pow_left hm _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_cost (hQ : w.StableBand F H P Q) (r : ℕ) :
    ∀ᶠ X in w.base, ∀ t c : ℕ, c ≤ (Nat.log 2 X)^(r*t) →
      c^2048 ≤ (Q X).card^t := by
  filter_upwards [hQ.lift_growth (r*2048)] with X hg
  obtain ⟨_,_,_,hm,_⟩ := hg
  intro t c hc
  exact e396_lift_cost_pow hm hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_cost_exp (hQ : w.StableBand F H P Q) (K : ℕ) :
    ∀ᶠ X in w.base, ∀ t c : ℕ, c ≤ K^t → c^2048 ≤ (Q X).card^t := by
  filter_upwards [hQ.lift_cost 1,w.cofinal (e396_tendsto_log.eventually_ge_atTop K)]
    with X hg hk
  intro t c hc
  exact hg t c (by rw [one_mul]; exact hc.trans (Nat.pow_le_pow_left hk _))


                                                                   
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_terminal_primes (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, let Z := Nat.log 2 X
      ∀ D : ℕ, 0 < D → 4*Z^2 ≤ Z^4*D ∧
        ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Z^2 ≤ S.card → X^k < ∏ p ∈ S, p := by
  filter_upwards [e396_tendsto_log.eventually_ge_atTop (2*k+4)] with X hX
  intro Z D hD
  have hh : 2*k+4 ≤ Z := hX
  have hz : 4 ≤ Z := by omega
  constructor
  · refine le_trans ?_ (Nat.le_mul_of_pos_right _ hD)
    rw [show 4 = 2+2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  intro S hs hs'
  have he : (Z+1)*k < Z^2 := by nlinarith
  calc
    _ ≤ (2^(Z+1))^k := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
    _ = 2^((Z+1)*k) := (pow_mul _ _ _).symm
    _ < 2^S.card := Nat.pow_lt_pow_right (by decide) (he.trans_le hs')
    _ = ∏ _p ∈ S, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod (fun p hp => (hs p hp).two_le)

                                                                      
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_height (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 0 < T) (k m : ℕ) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (P X) X
      (2*P X)^D ≤ X^8 ∧ (k^D)^m ≤ X := by
  filter_upwards [hQ.lift_growth 1,hQ.lift_length hH T hT,
    w.cofinal (e396_tendsto_log.eventually_ge_atTop (k^(m*4)))] with X hg hL hk
  intro D
  obtain ⟨_,hz,hp,_,_,_,_,_⟩ := hg
  rw [pow_one] at hp
  obtain ⟨_,_,_,hx,_⟩ := hL
  constructor
  · rw [mul_pow,show 8 = 4+4 by decide,pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (hz.trans hp) D).trans hx) hx
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,← pow_mul,mul_comm D,pow_mul k]
    exact (Nat.pow_le_pow_left (hk.trans hp) D).trans hx
end

              
section
open Filter Finset Topology

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_uniform (X Z T D M : ℕ) (σ η δ : ℝ) : Prop :=
  ∀ (A J V C K Y : Type) [Fintype A] [Fintype J] [Fintype V] [Nonempty A] [Nonempty J]
    [DecidableEq A] [DecidableEq J] [DecidableEq V] [DecidableEq K],
    Fintype.card A = M → Fintype.card V ≤ X^2 →
    ∀ (G : E396LiftGraph V (E396LiftLabel A J)) (R : E396LiftLaw G C),
    G.missing ≤ η * Fintype.card V →
    ∀ (cost : ℕ → ℕ), (∀ t, T ≤ t → t ≤ D → (cost t)^2048 ≤ M^t) →
    R.Comparison K T (Z^4) cost →
    ∀ r ≤ Z^2, ∀ L : R.Terminal Y D r,
    ∃ (U : Finset V) (d : V → Y), L.Fit Z T σ η δ U d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_fresh_inequality {T Z M : ℕ} {c : ℝ} (hc : 0 < c)
    (hz : 12*(T:ℝ)/c ≤ Z) (hm : Z^3 ≤ M) :
    12*(T:ℝ)*(Z:ℝ)^2 ≤ c*M := by
  have h := (div_le_iff₀ hc).mp hz
  have h' : (Z:ℝ)^3 ≤ M := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Z:ℝ)^2),
    mul_le_mul_of_nonneg_left h' hc.le]

variable {w : E396Window} {F : w.A} {H P : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {σ δ η c : ℝ} {T : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.uniform_at (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (hT : 10000 ≤ T)
    (hσ : 0 < σ) (hc : 0 < c) (hchunk : 4*e396_lift_eta σ T ≤ c/2)
    (hcoupling : 4*Real.sqrt (2*σ) ≤ 1/100000000)
    (hη : 0 < η) (hcut : 2*T*η + (2*T+1)*(c+η) + (η+2*η) ≤ δ)
    (hl : (T:ℝ)*η ≤ c/4) :
    ∀ᶠ X in w.base, e396_lift_uniform X (Nat.log 2 X) T (e396_lift_D T (P X) X)
      (Q X).card σ η δ := by
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  have he := hQ.lift_error hH T (by omega)
  filter_upwards [hQ.lift_bounds hH T hT hσ (by norm_num : (0:ℝ)<1/100000000) hc
      le_rfl hchunk hcoupling, hQ.lift_growth 3,ht.eventually_ge_atTop (12*T/c),
      he.eventually (gt_mem_nhds (by positivity : 0 < η/3)),
      w.cofinal (e396_lift_terminal_primes 1)] with X hb hg hZ he' hp
  let Z := Nat.log 2 X
  let n := e396_lift_n T (P X) X
  let D := e396_lift_D T (P X) X
  have hε : 3*((n:ℝ)+1)*e396_lift_eps Z ≤ η := by
    change ((n:ℝ)+1)*e396_lift_eps Z < η/3 at he'
    linarith
  obtain ⟨hD,_,_,_,hb⟩ := hb
  obtain ⟨_,_,_,hm,_⟩ := hg
  have hp' : 4*Z^2 ≤ Z^4*D := (hp D ((by omega : 0 < T).trans_le hD)).1
  intro A J V C K Y _ _ _ _ _ _ _ _ _ hM hV G R hG cost hcost S r hr L
  obtain ⟨hbound,hcount⟩ := hb (Fintype.card J) Fintype.card_pos
  have hs := hbound cost hcost
  have hcount' := hcount _ hV
  have hZ' := e396_lift_fresh_inequality hc hZ hm
  rw [← hM] at hs hcount' hZ'
  exact S.fit L hs (n:=n) rfl ((Nat.mul_le_mul_left 4 hr).trans hp') hcount'
    hη hcut hl hZ' hε hG

                                                                      
                                                                  
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.uniform_lift (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ T : ℕ in atTop, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ X in w.base, e396_lift_uniform X (Nat.log 2 X) T (e396_lift_D T (P X) X)
        (Q X).card σ η δ := by
  obtain ⟨σ,hσ,hc,h⟩ :=
    e396_lift_chunk_exists hδ (by norm_num : (0:ℝ) < 1/100000000)
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h] with T ht
  obtain ⟨η,hη,hcut,hl⟩ := e396_lift_small_loss T hδ
  exact ⟨η,hη,hQ.uniform_at hH ht.1 hσ (by positivity) ht.2 hc hη hcut hl⟩
end

                
section
open Finset

                                                                
                                                                  
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftAction (N : Type) [Group N] where
  act : N ≃* N
  factor : N

variable {N : Type} [Group N] (f g h : E396LiftAction N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftAction.empty (N : Type) [Group N] : E396LiftAction N :=
  ⟨MulEquiv.refl N,1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftAction.join : E396LiftAction N :=
  ⟨g.act.trans f.act, f.act g.factor * f.factor⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftAction.back : E396LiftAction N :=
  ⟨f.act.symm, f.act.symm f.factor⁻¹⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.empty_join : (E396LiftAction.empty N).join f = f := by
  cases f
  simp [empty,join]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.join_assoc :
    (f.join g).join h = f.join (g.join h) := by
  unfold join
  simp only [MulEquiv.trans_apply,map_mul,mul_assoc]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.cross_factor :
    (f.back.join (g.join h)).factor =
      f.act.symm (g.act h.factor * g.factor * f.factor⁻¹) := by
  simp [back,join]

                                                                   
                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftAction.Regular (U L : Subgroup N) : Prop where
  forward : ∀ z ∈ U, f.act z ∈ U
  reverse : ∀ z ∈ U, f.act.symm z ∈ U
  carry : ∀ z ∈ L, f.act z ∈ L
  undo : ∀ z ∈ L, f.act.symm z ∈ L
  factor : f.factor ∈ U

                                                                   
                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftAction.Drop (U L : Subgroup N) : Prop where
  carry : ∀ z ∈ U, f.act z ∈ L
  factor : f.factor ∈ U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftAction.Rel (L : Subgroup N) (a b : N) : Prop :=
  (f.act b)⁻¹ * f.factor * a ∈ L

variable {f g h} {U L : Subgroup N} {a b c : N}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Regular.empty (U L : Subgroup N) :
    (E396LiftAction.empty N).Regular U L :=
  ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h,U.one_mem⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Regular.join (hf : f.Regular U L) (hg : g.Regular U L) :
    (f.join g).Regular U L :=
  ⟨fun z hz => hf.forward _ (hg.forward z hz),fun z hz => hg.reverse _ (hf.reverse z hz),
    fun z hz => hf.carry _ (hg.carry z hz),fun z hz => hg.undo _ (hf.undo z hz),
    U.mul_mem (hf.forward _ hg.factor) hf.factor⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Regular.back (hf : f.Regular U L) :
    f.back.Regular U L :=
  ⟨hf.reverse,hf.forward,hf.undo,hf.carry,hf.reverse _ (U.inv_mem hf.factor)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Drop.join (hu : L ≤ U) (hf : f.Drop U L) (hg : g.Regular U L) :
    (f.join g).Drop U L :=
  ⟨fun _ hz => hf.carry _ (hg.forward _ hz),
    U.mul_mem (hu (hf.carry _ hg.factor)) hf.factor⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Regular.join_drop (hf : f.Regular U L) (hg : g.Drop U L) :
    (f.join g).Drop U L :=
  ⟨fun _ hz => hf.carry _ (hg.carry _ hz),U.mul_mem (hf.forward _ hg.factor) hf.factor⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Rel.empty (L : Subgroup N) (a : N) :
    (E396LiftAction.empty N).Rel L a a := by
  simp [E396LiftAction.empty,Rel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Rel.join (hf : f.Regular U L) (hx : f.Rel L a b)
    (hy : g.Rel L b c) : (f.join g).Rel L a c := by
  unfold Rel at *
  have ht := L.mul_mem (hf.carry _ hy) hx
  simpa only [E396LiftAction.join,MulEquiv.trans_apply,map_mul,map_inv,
    mul_assoc,mul_inv_cancel_left] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Rel.back (hf : f.Regular U L) (hx : f.Rel L a b) :
    f.back.Rel L b a := by
  unfold Rel at *
  have ht := hf.undo _ (L.inv_mem hx)
  simpa only [E396LiftAction.back,mul_inv_rev,inv_inv,map_mul,map_inv,
    MulEquiv.symm_apply_apply,mul_assoc] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Rel.adjust (hf : f.Regular U L) (hx : f.Rel L a b)
    (hy : (E396LiftAction.empty N).Rel L c b) : f.Rel L a c := by
  unfold Rel at *
  have ht := L.mul_mem (hf.carry _ (L.inv_mem hy)) hx
  simpa only [E396LiftAction.empty,MulEquiv.refl_apply,mul_one,mul_inv_rev,
    inv_inv,map_mul,map_inv,mul_assoc,mul_inv_cancel_left] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Rel.conjugate {k : E396LiftAction N} (hf : f.Rel L a b)
    (hk : k.Rel L a b) (he : f.act = k.act) :
    (f.act b)⁻¹ * (f.factor * k.factor⁻¹) * f.act b ∈ L := by
  unfold Rel at *
  rw [← he] at hk
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using L.mul_mem hf (L.inv_mem hk)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.Drop.cancel (hf : f.Drop U L) (hg : g.Regular U L)
    (hreg : (f.back.join (g.join h)).factor ∈ U) (ha : a ∈ L) (hb : b ∈ L) :
    g.Rel L (f.factor⁻¹*a) (h.factor⁻¹*b) := by
  rw [E396LiftAction.cross_factor] at hreg
  have hh := hf.carry _ hreg
  rw [MulEquiv.apply_symm_apply] at hh
  unfold Rel
  simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc] using
    L.mul_mem (L.inv_mem (hg.carry _ hb)) (L.mul_mem hh ha)
end

                   
section
open Finset

variable {V A J N : Type} [Group N] {G : E396LiftGraph V (E396LiftLabel A J)}

                                                                           
                                                                     
                                                                     
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport (G : E396LiftGraph V (E396LiftLabel A J)) (N : Type)
    [Group N] where
  edge : V → E396LiftLabel A J → E396LiftAction N
  U : A → Subgroup N
  L : A → Subgroup N
  sub : ∀ p, L p ≤ U p
  clip : N →* N
  idem : ∀ z, clip (clip z) = clip z
  clip_mem : ∀ p z, z ∈ U p → clip z ∈ L p
  regular : ∀ x a, G.ok x a → ∀ p, a.1 ≠ p → a.2.1 ≠ p → (edge x a).Regular (U p) (L p)
  drop : ∀ x a, G.ok x a → a.1 ≠ a.2.1 → (edge x a).Drop (U a.2.1) (L a.2.1)

variable (H : E396LiftTransport G N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.path : V → E396LiftList A J → E396LiftAction N
  | _, [] => E396LiftAction.empty N
  | x, a :: w => (H.edge x a).join (E396LiftTransport.path (G.step x a) w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.path_join (x : V) (w v : E396LiftList A J) :
    H.path x (w ++ v) = (H.path x w).join (H.path (G.finish x w) v) := by
  induction w generalizing x with
  | nil => simp only [List.nil_append,path,G.finish_nil,E396LiftAction.empty_join]
  | cons a w ih =>
    rw [List.cons_append,path,path,G.finish_cons,ih,E396LiftAction.join_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.reg_path {x : V} {w : E396LiftList A J} {p : A} {S : Finset V}
    (hw : G.walk S x w) (hp : p ∉ e396LiftLetters w) :
    (H.path x w).Regular (H.U p) (H.L p) := by
  induction w generalizing x with
  | nil => exact E396LiftAction.Regular.empty _ _
  | cons a w ih =>
    simp only [e396LiftLetters,List.flatMap_cons,List.cons_append,List.nil_append,
      List.mem_cons,not_or] at hp
    exact (H.regular x a hw.2.1 p (Ne.symm hp.1) (Ne.symm hp.2.1)).join
      (ih hw.2.2 hp.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mem_num {p : A} {w : E396LiftList A J}
    (hp : p ∈ w.map (fun a => a.2.1)) : p ∈ e396LiftLetters w := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact List.mem_flatMap.mpr ⟨a,ha,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.drop_path {x : V} {w : E396LiftList A J} {p : A} {S : Finset V}
    (hw : G.walk S x w) (hn : (e396LiftLetters w).Nodup)
    (hp : p ∈ w.map (fun a => a.2.1)) :
    (H.path x w).Drop (H.U p) (H.L p) := by
  induction w generalizing x with
  | nil => simp at hp
  | cons a w ih =>
    change (a.1 :: a.2.1 :: e396LiftLetters w).Nodup at hn
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    rw [List.map_cons,List.mem_cons] at hp
    rcases hp with rfl|hp
    · exact (H.drop x a hw.2.1 hn.1.1).join (H.sub _)
        (H.reg_path hw.2.2 hn.2.1)
    have h := e396_lift_mem_num hp
    exact (H.regular x a hw.2.1 p (fun e => hn.1.2 (e.symm ▸ h))
      (fun e => hn.2.1 (e.symm ▸ h))).join_drop (ih hw.2.2 hn.2.2 hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.side (x : V) (w : E396LiftList A J) (p : A) : N := by
  classical
  exact if (H.path x w).factor ∈ H.U p then
      (H.path x w).factor⁻¹ * H.clip (H.path x w).factor
    else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.side_legal (x : V) (w : E396LiftList A J) (p : A) :
    H.side x w p ∈ H.U p ∧ H.clip (H.side x w p) = 1 := by
  unfold side
  split
  · next h =>
      exact ⟨(H.U p).mul_mem ((H.U p).inv_mem h) (H.sub p (H.clip_mem p _ h)),
        by rw [map_mul,map_inv,H.idem,inv_mul_cancel]⟩
  · exact ⟨(H.U p).one_mem,map_one _⟩

variable [Fintype V]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.law : E396LiftLaw G N where
  legal _ p z := z ∈ H.U p ∧ H.clip z = 1
  compat x w p a b := G.walk univ x w ∧ p ∉ e396LiftLetters w ∧
    (H.path x w).Rel (H.L p) a b
  side := H.side
  side_legal := H.side_legal
  refl x p a _ := ⟨mem_univ _,by simp [e396LiftLetters],E396LiftAction.Rel.empty _ a⟩
  trans := by
    rintro x w v p a b c ⟨hw,hp,hx⟩ ⟨hv,hq,hy⟩
    refine ⟨(G.walk_append _ _ _ _).mpr ⟨hw,hv⟩,?_,?_⟩
    · rw [e396LiftLetters_append,List.mem_append]
      exact not_or.mpr ⟨hp,hq⟩
    rw [H.path_join]
    exact E396LiftAction.Rel.join (H.reg_path hw hp) hx hy
  adjust := by
    rintro x w p a b c ⟨hw,hp,hx⟩ ⟨_,_,hy⟩
    exact ⟨hw,hp,E396LiftAction.Rel.adjust (H.reg_path hw hp) hx hy⟩
end

              
section
open Finset Matrix
open scoped Matrix

                                                                       
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Jet (ι : Type) where
  den : ℤ
  num : ι → ℤ

variable {ι : Type} {p : ℕ} {C J : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jet.bound (z : E396Jet ι) (C : ℤ) := |z.den| ≤ C ∧ ∀ i, |z.num i| ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jet.agrees (p : ℕ) (u : ι → ℤ) (z : E396Jet ι) :=
  ∀ i, z.num i ≡ z.den * u i [ZMOD p]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Jet.coeff (z : E396Jet ι) (i : ι) : ℚ := z.num i / z.den

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_int_sum_modeq {α : Type*} (s : Finset α) {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact Int.ModEq.add (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mulvec_modeq (A : Matrix ι ι ℤ) {u v : ι → ℤ}
    (h : ∀ i, u i ≡ v i [ZMOD p]) :
    ∀ i, (A *ᵥ u) i ≡ (A *ᵥ v) i [ZMOD p] :=
  fun i => e396_int_sum_modeq univ fun j _ => (h j).mul_left (A i j)

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_solve_jet (A : Matrix ι ι ℤ) (b : ι → ℤ) : E396Jet ι :=
  ⟨A.det, A.cramer b⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_solve_jet_agrees {A : Matrix ι ι ℤ} {b u : ι → ℤ}
    (h : ∀ i, (A *ᵥ u) i ≡ b i [ZMOD p]) :
    E396Jet.agrees p u (e396_solve_jet A b) := by
  intro i
  have he := e396_mulvec_modeq A.adjugate h i
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,← cramer_eq_adjugate_mulVec] at he
  exact he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_jet_height (n : ℕ) (B : ℤ) : ℤ := n.factorial * B^n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_solve_jet_bound {A : Matrix ι ι ℤ} {b : ι → ℤ}
    (h : ∀ i j, |A i j| ≤ C) (hb : ∀ i, |b i| ≤ C) :
    (e396_solve_jet A b).bound (e396_jet_height (Fintype.card ι) C) := by
  have hd (M : Matrix ι ι ℤ) (hm : ∀ i j, |M i j| ≤ C) :
      |M.det| ≤ e396_jet_height (Fintype.card ι) C := by
    have hu := Matrix.det_le (A:=M) (abv:=AbsoluteValue.abs) (x:=C) hm
    simpa [e396_jet_height, nsmul_eq_mul] using hu
  refine ⟨hd A h,fun i => ?_⟩
  change |A.cramer b i| ≤ _
  rw [cramer_apply]
  apply hd
  intro r c
  by_cases he : c = i
  · subst c
    simpa using hb r
  · simpa [Matrix.updateCol_ne he] using h r c


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_det_nz_of_mod {A B : Matrix ι ι ℤ} (h : ∀ i j, A i j ≡ B i j [ZMOD p])
    (hB : ¬ (p:ℤ) ∣ B.det) : A.det ≠ 0 := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have he : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i j)
  have he' : (A.det : ZMod p) = B.det := by
    change f _ = f _
    rw [RingHom.map_det,RingHom.map_det,he]
  intro hx
  rw [hx,Int.cast_zero] at he'
  exact hB ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he'.symm)
end

              
section
open Finset Matrix

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_exact {z : ℤ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p) (h : ∀ p ∈ S, z ≡ 0 [ZMOD p])
    (hl : |z| < ((∏ p ∈ S, p : ℕ):ℤ)) : z = 0 := by
  have hh : (∏ p ∈ S, p) ∣ z.natAbs := by
    refine prod_primes_dvd _ (fun p h₁ => (hp p h₁).prime) fun p h₁ => ?_
    have he := Int.natAbs_dvd_natAbs.mpr (Int.modEq_zero_iff_dvd.mp (h p h₁))
    simpa using he
  by_contra hz
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh
  have he' := Int.ofNat_le.mpr he
  rw [Int.natCast_natAbs] at he'
  exact hl.not_ge he'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_many {z : ℤ} {S : Finset ℕ} {R n : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ R ≤ p) (h : ∀ p ∈ S, z ≡ 0 [ZMOD p])
    (hR : 0 < R) (hn : n ≤ S.card) (hl : |z| < ((R^n:ℕ):ℤ)) : z = 0 := by
  refine e396_prime_exact (fun p h₁ => (hp p h₁).1) h (hl.trans_le (Int.ofNat_le.mpr ?_))
  refine (Nat.pow_le_pow_right hR hn).trans ?_
  simpa only [prod_const] using prod_le_prod (s:=S) (f:=fun _ => R)
    (g:=fun p => p) (fun p h₁ => (hp p h₁).2)

variable {ι : Type} {p : ℕ} {u v : ι → ℤ} {x y : E396Jet ι} {C J : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_homogeneous (d : ℤ) (w : ι → ℤ) : Option ι → ℤ
  | none => d
  | some i => w i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.agrees.homogeneous (ha : E396Jet.agrees p u x) (i : Option ι) :
    e396_homogeneous x.den x.num i ≡ x.den * e396_homogeneous 1 u i [ZMOD p] := by
  cases i with
  | none => simp [e396_homogeneous]
  | some i => exact ha i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.bound.homogeneous (hb : x.bound J) (i : Option ι) :
    |e396_homogeneous x.den x.num i| ≤ J := by
  cases i with
  | none => exact hb.1
  | some i => exact hb.2 i

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_bilinear (A : Matrix (Option ι) (Option ι) ℤ) (f g : Option ι → ℤ) :=
  ∑ i, ∑ j, A i j * f i * g j

variable {A : Matrix (Option ι) (Option ι) ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.agrees.bilinear (ha : E396Jet.agrees p u x) (hb : E396Jet.agrees p v y)
    (hc : e396_bilinear A (e396_homogeneous 1 u) (e396_homogeneous 1 v) ≡ 0 [ZMOD p]) :
    e396_bilinear A (e396_homogeneous x.den x.num) (e396_homogeneous y.den y.num) ≡ 0 [ZMOD p] := by
  have hh := hc.mul_left (x.den*y.den)
  rw [mul_zero] at hh
  refine Int.ModEq.trans ?_ hh
  unfold e396_bilinear
  rw [mul_sum]
  refine e396_int_sum_modeq _ fun i _ => ?_
  rw [mul_sum]
  refine e396_int_sum_modeq _ fun j _ => ?_
  refine Int.ModEq.trans (((ha.homogeneous i).mul_left (A i j)).mul (hb.homogeneous j)) ?_
  ring_nf
  rfl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_edge_height (m : ℕ) (C J : ℤ) := (m+1:ℤ)^2 * C * J^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.bound.bilinear (hx : x.bound J) (hy : y.bound J)
    (hA : ∀ i j, |A i j| ≤ C) :
    |e396_bilinear A (e396_homogeneous x.den x.num) (e396_homogeneous y.den y.num)| ≤
      e396_edge_height (Fintype.card ι) C J := by
  calc
    _ ≤ ∑ _i : Option ι, ∑ _j : Option ι, C * J * J := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [abs_mul,abs_mul]
      have hc := (abs_nonneg _).trans (hA i j)
      have hj := (abs_nonneg _).trans hx.1
      gcongr
      · exact hA i j
      · exact hx.homogeneous _
      · exact hy.homogeneous _
    _ = _ := by simp [e396_edge_height]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_edge_exact {S : Finset ℕ} {R n : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ R ≤ p)
    (ha : ∀ p ∈ S, ∃ u v, E396Jet.agrees p u x ∧ E396Jet.agrees p v y ∧
      e396_bilinear A (e396_homogeneous 1 u) (e396_homogeneous 1 v) ≡ 0 [ZMOD p])
    (hx : x.bound J) (hy : y.bound J) (hA : ∀ i j, |A i j| ≤ C)
    (hR : 0 < R) (hn : n ≤ S.card)
    (hl : e396_edge_height (Fintype.card ι) C J < ((R^n:ℕ):ℤ)) :
    e396_bilinear A (e396_homogeneous x.den x.num) (e396_homogeneous y.den y.num) = 0 := by
  refine e396_prime_many hp ?_ hR hn ((hx.bilinear hy hA).trans_lt hl)
  intro p h
  obtain ⟨_,_,hu,hv,he⟩ := ha p h
  exact hu.bilinear hv he
end

             
section
open Finset Polynomial Function

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fwd_bound (f : ℚ → ℚ) (a B : ℚ) (d : ℕ)
    (h : ∀ i : ℕ, i ≤ d → |f (a+i)| ≤ B) :
    |(fwdDiff 1)^[d] f a| ≤ 2^d * B := by
  induction d generalizing a with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    rw [iterate_succ_apply',fwdDiff,pow_succ]
    have h₀ := ih a (fun i hi => h i (by omega))
    have h₁ := ih (a+1) (fun i hi => by
      rw [add_assoc,add_comm 1]
      simpa using h (i+1) (by omega))
    exact (abs_sub _ _).trans (by linarith only [h₀,h₁])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_leading_bound (P : Polynomial ℚ) (a h B : ℚ) (hp : 0 < h)
    (hb : ∀ i : ℕ, i ≤ P.natDegree → |P.eval (a+h*i)| ≤ B) :
    |P.leadingCoeff| * h^P.natDegree * P.natDegree.factorial ≤ 2^P.natDegree * B := by
  let Q : Polynomial ℚ := C a + C h * X
  have hn : Q.natDegree = 1 := by
    unfold Q
    rw [add_comm,natDegree_add_C,natDegree_C_mul_X h hp.ne']
  have hl : Q.leadingCoeff = h := by
    rw [leadingCoeff,hn]
    simp [Q]
  have hd : (P.comp Q).natDegree = P.natDegree := by rw [natDegree_comp,hn,mul_one]
  have hc : (P.comp Q).leadingCoeff = P.leadingCoeff * h ^ P.natDegree := by
    rw [leadingCoeff_comp (by omega : Q.natDegree ≠ 0),hl]
  have he := e396_fwd_bound (P.comp Q).eval 0 B (P.comp Q).natDegree (fun i hi => by
    rw [hd] at hi
    simpa [eval_comp,Q] using hb i hi)
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,hc,hd] at he
  simpa only [Pi.natCast_apply, smul_eq_mul,abs_mul,abs_pow,abs_of_pos hp,Nat.abs_cast] using he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_constant (P : Polynomial ℚ) (a h B : ℚ) {d : ℕ}
    (hd : P.natDegree ≤ d) (hp : 1 ≤ h) (hb : 0 ≤ B)
    (hw : ∀ i : ℕ, i ≤ d → |P.eval (a+h*i)| ≤ B) (D : ℕ) (hD : 0 < D)
    (K : ℕ) (hi : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, (z:ℚ) = D * P.coeff i ∧ (K:ℤ) ∣ z)
    (hl : (D:ℚ) * (2^d * B) < K*h) : P.natDegree = 0 := by
  by_contra! hne
  have hn := Nat.pos_of_ne_zero hne
  obtain ⟨z,hz,hk⟩ := hi P.natDegree hn hd
  change (z:ℚ) = D * P.leadingCoeff at hz
  have hd' : (0:ℚ) < D := by exact_mod_cast hD
  have hP : P ≠ 0 := by intro he; simp [he] at hne
  have hle : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hz' : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact (mul_ne_zero hd'.ne' hle) hz.symm
  have hv : (K:ℚ) ≤ (D:ℚ) * |P.leadingCoeff| := by
    rw [← abs_of_pos hd',← abs_mul,← hz]
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hz') (Int.natAbs_dvd_natAbs.mpr hk)
    rw [Int.natAbs_natCast] at hh
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hh
  have hu := e396_leading_bound P a h B (by linarith) (fun i he => hw i (he.trans hd))
  have hs : (1:ℚ) ≤ P.natDegree.factorial := by exact_mod_cast Nat.factorial_pos _
  have hnn : 0 ≤ h := by linarith
  have hx : K*h ≤ (D:ℚ) * (2^d*B) :=
    calc
      _ ≤ (D * |P.leadingCoeff|) * h := mul_le_mul_of_nonneg_right hv hnn
      _ ≤ (D * |P.leadingCoeff|) * h^P.natDegree :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hp hn.ne') (by positivity)
      _ ≤ (D * |P.leadingCoeff|) * h^P.natDegree * P.natDegree.factorial :=
        le_mul_of_one_le_right (by positivity) hs
      _ = (D:ℚ) * (|P.leadingCoeff| * h^P.natDegree * P.natDegree.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hd) hb)) hd'.le
  exact hl.not_ge hx


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prod_congruence {S : Finset ℕ} {R n : ℕ} {z : ℤ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ R ≤ p)
    (h : ∀ p ∈ S, (p:ℤ) ∣ z) (hR : 0 < R) (hn : n ≤ S.card) :
    (∏ p ∈ S, p:ℕ) ∣ z.natAbs ∧ R^n ≤ ∏ p ∈ S, p := by
  constructor
  · refine prod_primes_dvd _ (fun p h₁ => (hp p h₁).1.prime) fun p h₁ => ?_
    simpa using Int.natAbs_dvd_natAbs.mpr (h p h₁)
  refine (Nat.pow_le_pow_right hR hn).trans ?_
  simpa only [prod_const] using prod_le_prod (s:=S) (f:=fun _ => R)
    (g:=fun p => p) (fun p h₁ => (hp p h₁).2)

                                                                      
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_poly_gap (P : Polynomial ℚ) (B : ℚ) (S : Finset ℕ) : Prop :=
  ∃ (d D : ℕ) (a h : ℚ), 0 < D ∧ 1 ≤ h ∧ P.natDegree ≤ d ∧
    (∀ i : ℕ, i ≤ d → |P.eval (a+h*i)| ≤ B) ∧
    (D:ℚ) * (2^d * B) < ((∏ p ∈ S, p:ℕ):ℚ)*h ∧
    ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, (z:ℚ) = D * P.coeff i ∧ ∀ p ∈ S, (p:ℤ) ∣ z


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_gap.constantForm {P : Polynomial ℚ} {S : Finset ℕ} {B : ℚ} (hb : 0 ≤ B)
    (hp : ∀ p ∈ S, Nat.Prime p) (hg : e396_poly_gap P B S) :
    P = C (P.coeff 0) ∧ |P.coeff 0| ≤ B := by
  obtain ⟨d,D,a,h,hD,hh,hd,hw,hl,hi⟩ := hg
  have hn := e396_poly_constant P a h B hd hh hb hw D hD _ (by
    intro i hi' hd'
    obtain ⟨z,he,hz⟩ := hi i hi' hd'
    refine ⟨z,he, Int.natAbs_dvd_natAbs.mp ?_⟩
    rw [Int.natAbs_natCast]
    exact (e396_prod_congruence (fun p h => ⟨hp p h,(hp p h).pos⟩) hz
      (by decide : 0 < 1) (Nat.zero_le _)).1) hl
  have he := eq_C_of_natDegree_eq_zero hn
  refine ⟨he,?_⟩
  have h := hw 0 (Nat.zero_le _)
  rw [he,eval_C] at h
  exact h
end

                
section
open Finset

variable {V A J C : Type} {t : ℕ} [Fintype V] {G : E396LiftGraph V (E396LiftLabel A J)}
    (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.works (Q : R.Chart) (x : V) (w : E396LiftList A J) (p : A) : Prop :=
  p ∉ e396LiftLetters w ∧ R.compat x w p (Q.jet x p) (Q.jet (G.finish x w) p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.allThree (Q : R.Chart) (w : E396LiftList A J)
    (d : e396_liftData V A J t) (p : A) : Prop :=
  R.works Q d.1 w p ∧ R.works Q d.1 (List.ofFn d.2.2.1) p ∧
    R.works Q (G.finish d.1 w) (List.ofFn d.2.2.2) p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.ready_works {Q : R.Chart} {x : V} {w : E396LiftList A J}
    {p : A} (h : R.ready Q x w) (hp : p ∈ Q.slots) (hb : p ∉ R.bad Q x w) :
    R.works Q x w p :=
  ⟨fun h' => h.2.1.2 p h' hp,Classical.byContradiction fun h' =>
    hb ((R.bad_mem _ _ _ _).mpr ⟨hp,h'⟩)⟩

variable [DecidableEq A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.omitThree (Q : R.Chart) (w : E396LiftList A J)
    (d : e396_liftData V A J t) : Finset A :=
  R.bad Q d.1 w ∪
    (R.bad Q d.1 (List.ofFn d.2.2.1) ∪ R.bad Q (G.finish d.1 w) (List.ofFn d.2.2.2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.omitThree_card {Q : R.Chart} {w : E396LiftList A J}
    {d : e396_liftData V A J t} (h : R.triple Q w d) :
    16*(R.omitThree Q w d).card ≤ 3*Q.slots.card := by
  obtain ⟨hw,hu,hv⟩ := h
  have hc : (R.omitThree Q w d).card ≤ (R.bad Q d.1 w).card +
      ((R.bad Q d.1 (List.ofFn d.2.2.1)).card +
       (R.bad Q (G.finish d.1 w) (List.ofFn d.2.2.2)).card) :=
    (card_union_le _ _).trans (Nat.add_le_add (le_refl _) (card_union_le _ _))
  have := hw.2.2
  have := hu.2.2
  have := hv.2.2
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.triple_works {Q : R.Chart} {w : E396LiftList A J}
    {d : e396_liftData V A J t} {p : A} (h : R.triple Q w d)
    (hp : p ∈ Q.slots) (hb : p ∉ R.omitThree Q w d) :
    R.allThree Q w d p := by
  rw [omitThree,mem_union,mem_union] at hb
  push Not at hb
  exact ⟨R.ready_works h.1 hp hb.1,R.ready_works h.2.1 hp hb.2.1,
    R.ready_works h.2.2 hp hb.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.common_slots {Q : R.Chart} {w : E396LiftList A J}
    {d e : e396_liftData V A J t} (hd : R.triple Q w d) (he : R.triple Q w e) :
    ∃ S : Finset A, Q.slots.card ≤ 2*S.card ∧
      ∀ p ∈ S, R.allThree Q w d p ∧ R.allThree Q w e p := by
  let L := R.omitThree Q w d ∪ R.omitThree Q w e
  refine ⟨Q.slots \ L,?_,?_⟩
  · have hc : Q.slots.card ≤ (Q.slots \ L).card + L.card :=
      (card_le_card (show Q.slots ⊆ Q.slots \ L ∪ L by
        intro p hp
        by_cases h : p ∈ L
        · exact mem_union.mpr (Or.inr h)
        exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,h⟩)))).trans (card_union_le _ _)
    have h₁ := R.omitThree_card hd
    have h₂ := R.omitThree_card he
    have h₃ : L.card ≤ (R.omitThree Q w d).card + (R.omitThree Q w e).card :=
      card_union_le _ _
    omega
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    exact ⟨R.triple_works hd hp (fun h => hp' (mem_union.mpr (Or.inl h))),
      R.triple_works he hp (fun h => hp' (mem_union.mpr (Or.inr h)))⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.poly_gap_of_triples {Q : R.Chart} {w : E396LiftList A J}
    {d e : e396_liftData V A J t} (hd : R.triple Q w d) (he : R.triple Q w e)
    {T B r M D k : ℕ} (ht : t = T ∨ B*t ≤ 2*Q.slots.card)
    (hB : 4*r ≤ B) (hM : 0 < M) (label : A → ℕ) (hinj : Function.Injective label)
    (hprime : ∀ p, (label p).Prime ∧ M ≤ label p)
    {P : Polynomial ℚ} {x h b : ℚ}
    (hD : 0 < D) (hh : 1 ≤ h) (hdg : P.natDegree ≤ k)
    (hval : ∀ i : ℕ, i ≤ k → |P.eval (x+h*i)| ≤ b)
    (hexp : (D:ℚ) * (2^k * b) < (M:ℚ)^(r*t))
    (hbase : t = T → (M:ℚ)^(r*T) ≤ h)
    (hclear : ∀ j, 0 < j → j ≤ k → ∃ z : ℤ, (z:ℚ) = D * P.coeff j ∧
      ∀ p, R.allThree Q w d p → R.allThree Q w e p → (label p:ℤ) ∣ z) :
    ∃ S, (∀ p ∈ S, Nat.Prime p) ∧ e396_poly_gap P b S := by
  obtain ⟨S,hS,hgood⟩ := R.common_slots hd he
  let L := S.image label
  have hp (p : ℕ) (hp : p ∈ L) : p.Prime ∧ M ≤ p := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact hprime q
  refine ⟨L,fun p h => (hp p h).1,k,D,x,h,hD,hh,hdg,hval,?_,?_⟩
  · have hl : M^L.card ≤ ∏ p ∈ L, p := by
      simpa only [prod_const] using prod_le_prod (s:=L) (f:=fun _ => M)
        (g:=fun p => p) (fun p h => (hp p h).2)
    apply hexp.trans_le
    rcases ht with ht|ht
    · have hpos : (1:ℚ) ≤ ((∏ p ∈ L, p : ℕ):ℚ) := by
        exact_mod_cast (show 1 ≤ ∏ p ∈ L, p from (pow_pos hM _).trans_le hl)
      rw [ht]
      exact (hbase ht).trans (le_mul_of_one_le_left (by linarith) hpos)
    · have hn := (Nat.mul_le_mul_right t hB).trans ht
      rw [mul_assoc] at hn
      have hj : r*t ≤ L.card := by
        unfold L
        rw [card_image_of_injective S hinj]
        omega
      have hs : (M:ℚ)^(r*t) ≤ ((∏ p ∈ L, p:ℕ):ℚ) :=
        by exact_mod_cast (Nat.pow_le_pow_right hM hj).trans hl
      exact hs.trans (le_mul_of_one_le_right (by positivity) hh)
  · intro j hj hk
    obtain ⟨z,hz,hz'⟩ := hclear j hj hk
    refine ⟨z,hz,?_⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hz' q (hgood q hq).1 (hgood q hq).2
end

             
section
open Finset

variable {V A J N : Type} [Group N] {G : E396LiftGraph V (E396LiftLabel A J)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396LiftKey (V N : Type) [Group N] := V × V × E396LiftAction N

variable (H : E396LiftTransport G N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.key (x : V) (w u v : E396LiftList A J) : E396LiftKey V N :=
  (G.finish x u, G.finish (G.finish x w) v,
    (H.path x u).back.join ((H.path x w).join (H.path (G.finish x w) v)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.finish_unique {L : Type} (G : E396LiftGraph V L)
    {x y : V} {u : List L} {S : Finset V}
    (hx : G.walk S x u) (hy : G.walk S y u) (he : G.finish x u = G.finish y u) : x = y := by
  induction u generalizing x y with
  | nil => exact he
  | cons a u ih =>
    have h := ih hx.2.2 hy.2.2 he
    exact (G.back x a hx.2.1).2.symm.trans
      ((congrArg (fun z => G.step z (G.rev a)) h).trans (G.back y a hy.2.1).2)

variable [Fintype V] [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.den (k : E396LiftKey V N) : Finset A := by
  classical
  exact univ.filter fun p => k.2.2.factor ∉ H.U p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.start (x y : V) (w u v : E396LiftList A J)
    (hx : G.walk univ x u) (hy : G.walk univ y u)
    (h : H.key x w u v = H.key y w u v) : x = y :=
  G.finish_unique hx hy (congrArg Prod.fst h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.support (x : V) (w u v : E396LiftList A J)
    (hw : G.walk univ x w) (hu : G.walk univ x u)
    (hv : G.walk univ (G.finish x w) v) (p : A) (hp : p ∈ H.den (H.key x w u v)) :
    p ∈ e396LiftLetters u ∨ p ∈ e396LiftLetters v ∨ p ∈ e396LiftLetters w := by
  classical
  by_contra! h
  have ha := (H.reg_path hu h.1).back.join
    ((H.reg_path hw h.2.2).join (H.reg_path hv h.2.1))
  exact (mem_filter.mp hp).2 ha.factor

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.cancel (x : V) (w u v : E396LiftList A J) (p : A)
    (hw : G.walk univ x w) (hu : G.walk univ x u)
    (hv : G.walk univ (G.finish x w) v) (hnu : (e396LiftLetters u).Nodup)
    (hnv : (e396LiftLetters v).Nodup)
    (hpu : p ∈ u.map (fun a => a.2.1)) (hpv : p ∈ v.map (fun a => a.2.1))
    (hwp : p ∉ e396LiftLetters w) (hp : p ∉ H.den (H.key x w u v)) :
    H.law.compat x w p (H.law.side x u p) (H.law.side (G.finish x w) v p) := by
  classical
  have h₁ := H.drop_path hu hnu hpu
  have h₂ := H.drop_path hv hnv hpv
  have h₃ : (H.key x w u v).2.2.factor ∈ H.U p :=
    Classical.byContradiction fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨hw,hwp,?_⟩
  change (H.path x w).Rel (H.L p) (H.side x u p) (H.side (G.finish x w) v p)
  unfold side
  rw [ite_eq_left h₁.factor,ite_eq_left h₂.factor]
  exact h₁.cancel (H.reg_path hw hwp) h₃ (H.clip_mem _ _ h₁.factor) (H.clip_mem _ _ h₂.factor)


variable {t : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.cross (w : E396LiftList A J) (d : e396_liftData V A J t) :
    E396LiftKey V N :=
  H.key d.1 w (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.cross_rel {Q : H.law.Chart} {w : E396LiftList A J}
    {d : e396_liftData V A J t} {p : A} (h : H.law.allThree Q w d p) :
    (H.cross w d).2.2.Rel (H.L p) (Q.jet (H.cross w d).1 p) (Q.jet (H.cross w d).2.1 p) := by
  obtain ⟨⟨_,hw,hpw,h₁⟩,⟨_,hu,hpu,h₂⟩,⟨_,_,_,h₃⟩⟩ := h
  have hf := H.reg_path hu hpu
  exact E396LiftAction.Rel.join hf.back (E396LiftAction.Rel.back hf h₂)
    (E396LiftAction.Rel.join (H.reg_path hw hpw) h₁ h₃)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.cross_difference {Q : H.law.Chart} {w : E396LiftList A J}
    {d e : e396_liftData V A J t} {p : A} (hd : H.law.allThree Q w d p)
    (he : H.law.allThree Q w e p)
    (hx : (H.cross w d).1 = (H.cross w e).1)
    (hy : (H.cross w d).2.1 = (H.cross w e).2.1)
    (ha : (H.cross w d).2.2.act = (H.cross w e).2.2.act) :
    ∃ z : N, z⁻¹ * ((H.cross w d).2.2.factor * (H.cross w e).2.2.factor⁻¹) * z ∈ H.L p := by
  have h := H.cross_rel he
  rw [← hx,← hy] at h
  exact ⟨_, (H.cross_rel hd).conjugate h ha⟩
end

                 
section
open Finset

                                                                      
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftRes (p : ℕ) (u : ℚ) (a : ℤ) : Prop :=
  ∃ d k : ℤ, ¬ (p:ℤ) ∣ d ∧ (u - a) * d = (p:ℚ) * k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftIntegral (p : ℕ) (u : ℚ) : Prop := ∃ a : ℤ, E396LiftRes p u a

variable {p : ℕ} {u v : ℚ} {a b : ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.int (hp : p.Prime) (a : ℤ) : E396LiftRes p a a :=
  ⟨1,0,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.zero (hp : p.Prime) : E396LiftRes p 0 0 := by
  simpa using E396LiftRes.int hp 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.neg (hu : E396LiftRes p u a) : E396LiftRes p (-u) (-a) := by
  obtain ⟨d,k,hd,h⟩ := hu
  refine ⟨d,-k,hd,?_⟩
  push_cast
  linarith only [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.add (hp : p.Prime) (hu : E396LiftRes p u a) (hv : E396LiftRes p v b) :
    E396LiftRes p (u+v) (a+b) := by
  obtain ⟨d,k,hd,h⟩ := hu
  obtain ⟨e,j,he,g⟩ := hv
  refine ⟨d*e,k*e+j*d,fun q =>
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd q).elim hd he,?_⟩
  push_cast
  linarith only [congrArg (fun z : ℚ => z*e) h,congrArg (fun z : ℚ => z*d) g]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.sub (hp : p.Prime) (hu : E396LiftRes p u a) (hv : E396LiftRes p v b) :
    E396LiftRes p (u-v) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact E396LiftRes.add hp hu hv.neg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.mul (hp : p.Prime) (hu : E396LiftRes p u a) (hv : E396LiftRes p v b) :
    E396LiftRes p (u*v) (a*b) := by
  obtain ⟨d,k,hd,h⟩ := hu
  obtain ⟨e,j,he,g⟩ := hv
  refine ⟨d*e,k*b*e+j*a*d+p*k*j,fun q =>
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd q).elim hd he,?_⟩
  push_cast
  have hh : u*d = a*d + (p:ℚ)*k := by linarith only [h]
  have gg : v*e = b*e + (p:ℚ)*j := by linarith only [g]
  linarith only [congrArg₂ (· * ·) hh gg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.sum {ι : Type*} (hp : p.Prime) (s : Finset ι) {U : ι → ℚ} {A : ι → ℤ}
    (h : ∀ i ∈ s, E396LiftRes p (U i) (A i)) :
    E396LiftRes p (∑ i ∈ s, U i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using E396LiftRes.zero hp
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact E396LiftRes.add hp (h x (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.int_modeq (hp : p.Prime) (hu : E396LiftRes p (a:ℚ) b) :
    a ≡ b [ZMOD p] := by
  obtain ⟨d,k,hd,h⟩ := hu
  have he : (a-b)*d = p*k := by exact_mod_cast h
  have hk : (p:ℤ) ∣ a-b := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨_,he⟩).resolve_right hd
  exact Int.modEq_comm.mp (Int.modEq_iff_dvd.mpr hk)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.modeq (hp : p.Prime) (hu : E396LiftRes p u a) (hv : E396LiftRes p u b) :
    a ≡ b [ZMOD p] := by
  have h := E396LiftRes.sub hp hu hv
  rw [sub_self,← Int.cast_zero] at h
  exact Int.modEq_comm.mp (Int.modEq_iff_dvd.mpr (Int.modEq_zero_iff_dvd.mp (h.int_modeq hp).symm))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftRes.dvd_clear (hp : p.Prime) (hu : E396LiftRes p u 0)
    {D : ℕ} (h : (a:ℚ) = D * u) : (p:ℤ) ∣ a := by
  have hh := E396LiftRes.mul hp (E396LiftRes.int hp (D:ℤ)) hu
  rw [Int.cast_natCast,← h,mul_zero] at hh
  exact Int.modEq_zero_iff_dvd.mp (hh.int_modeq hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.of_den (hp : p.Prime) (hu : ¬p ∣ u.den) : E396LiftIntegral p u := by
  let : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := (u.num:ZMod p) / u.den
  let a := (r.val : ℤ)
  have he : (a : ZMod p) * u.den = u.num := by
    unfold a
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ (fun h => hu ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hk : (p:ℤ) ∣ u.num - a*u.den := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,he,sub_self]
  obtain ⟨k,hk⟩ := hk
  refine ⟨a,u.den,k,by exact_mod_cast hu,?_⟩
  rw [Int.cast_natCast u.den,sub_mul,Rat.mul_den_eq_num]
  exact_mod_cast hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftResidue (p : ℕ) (u : ℚ) : ℤ := by
  classical
  exact if h : E396LiftIntegral p u then h.choose else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftIntegral.res (h : E396LiftIntegral p u) :
    E396LiftRes p u (e396LiftResidue p u) := by
  unfold e396LiftResidue
  rw [dite_eq_left h]
  exact h.choose_spec
end

                  
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.Loop (H : E396LiftTransport G N) (x : V)
    (w v : E396LiftList A J) : E396LiftAction N :=
  (H.path x w).join (H.path x v).back

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftAction.correction (H : E396LiftTransport G N)
    (f : E396LiftAction N) (z : N) : N :=
  f.factor * z * (H.clip f.factor)⁻¹

                                                                       
                                                                     
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Features (H : E396LiftTransport G N)
    (I : Type) [Fintype I] where
  label : A → ℕ
  hinj : Function.Injective label
  primes : ∀ p, (label p).Prime
  val : N → I → ℚ
  sep : ∀ u v, H.clip u = 1 → H.clip v = 1 → val u = val v → u = v
  base : ∀ x a, G.ok x a → ∀ u, H.clip u = 1 ↔ H.clip ((H.edge x a).act u) = 1
  integral : ∀ p, ∀ u ∈ H.U p, ∀ i, E396LiftIntegral (label p) (val u i)
  strong : ∀ p, ∀ u ∈ H.L p, H.clip u = 1 → ∀ i, E396LiftRes (label p) (val u i) 0
  left : ∀ p, ∀ u ∈ H.U p, H.clip u = 1 → ∀ i, ∃ W : I → ℚ,
    (∀ j, E396LiftIntegral (label p) (W j)) ∧ ∀ z, H.clip z = 1 →
      val (u*z) i = val u i + ∑ j, W j * val z j

variable {H : E396LiftTransport G N} (F : H.Features I)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.correction_base {f : E396LiftAction N} {u : N}
    (hu : H.clip u = 1) : H.clip (f.correction H u) = 1 := by
  simp only [correction,map_mul,map_inv,H.idem,hu,mul_one,mul_inv_cancel]

include F in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.path_base {S : Finset V} {x : V}
    {w : E396LiftList A J} (hw : G.walk S x w) (u : N) :
    H.clip u = 1 ↔ H.clip ((H.path x w).act u) = 1 := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons a w ih => exact (ih hw.2.2).trans (F.base _ _ hw.2.1 _)

include F in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.loop_base {S : Finset V} {x : V}
    {w v : E396LiftList A J} (hw : G.walk S x w) (hv : G.walk S x v) (u : N) :
    H.clip u = 1 ↔ H.clip ((H.Loop x w v).act u) = 1 := by
  have hh := F.path_base hv ((H.path x v).act.symm u)
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh.symm.trans (F.path_base hw _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.translated (p : A) (u z : N)
    (hu : u ∈ H.U p) (hz : z ∈ H.L p) (hcu : H.clip u = 1) (hcz : H.clip z = 1)
    (i : I) : E396LiftRes (F.label p) (F.val (u*z) i - F.val u i) 0 := by
  obtain ⟨W,hW,ht⟩ := F.left p u hu hcu i
  have he (j : I) : E396LiftRes (F.label p) (W j * F.val z j) 0 := by
    simpa using E396LiftRes.mul (F.primes p) (hW j).res (F.strong p z hz hcz j)
  rw [ht z hcz,add_sub_cancel_left]
  simpa only [sum_const_zero] using E396LiftRes.sum (F.primes p) univ
    (U:=fun j => W j * F.val z j) (A:=fun _ => 0) (fun j _ => he j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.difference {f : E396LiftAction N} {p : A} {u v : N}
    (hf : f.Regular (H.U p) (H.L p)) (h : f.Rel (H.L p) u v)
    (hu : H.clip u = 1) (hv : v ∈ H.U p) (hb : H.clip (f.act v) = 1) (i : I) :
    E396LiftRes (F.label p) (F.val (f.act v) i - F.val (f.correction H u) i) 0 := by
  let z := (f.act v)⁻¹ * f.factor * u * (H.clip f.factor)⁻¹
  have hz : z ∈ H.L p :=
    (H.L p).mul_mem h ((H.L p).inv_mem (H.clip_mem p _ hf.factor))
  have hcz : H.clip z = 1 := by
    simp only [z,map_mul,map_inv,H.idem,hu,hb,inv_one,one_mul,mul_one,mul_inv_cancel]
  have he : f.act v * z = f.correction H u := by
    simp only [z,E396LiftAction.correction,mul_assoc,mul_inv_cancel_left]
  have ht := F.translated p (f.act v) z (hf.forward _ hv) hz hb hcz i
  rw [he] at ht
  simpa only [neg_sub,neg_zero] using ht.neg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.loop_rel [Fintype V] {x : V} {w v : E396LiftList A J}
    {p : A} {a b : N}
    (hw : H.law.compat x w p a b) (hv : H.law.compat x v p a b) :
    (H.Loop x w v).Rel (H.L p) a a :=
  E396LiftAction.Rel.join (H.reg_path hw.1 hw.2.1) hw.2.2
    (E396LiftAction.Rel.back (H.reg_path hv.1 hv.2.1) hv.2.2)
end

               
section
open Finset

variable {A J : Type} {π : A → ℕ} {w v : E396LiftList A J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftLetters_perm (w : E396LiftList A J) :
    (e396LiftLetters w).Perm (w.map Prod.fst ++ w.map (fun a => a.2.1)) := by
  induction w with
  | nil => simp [e396LiftLetters]
  | cons a w ih =>
    simp only [e396LiftLetters,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append]
    exact ((ih.cons _).trans List.perm_middle.symm).cons _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftPrimeProd (π : A → ℕ) (u : List A) : ℕ := (u.map π).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_pos (hp : ∀ a, (π a).Prime) (u : List A) :
    0 < e396LiftPrimeProd π u := by
  apply List.prod_pos
  intro p h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact (hp a).pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_mem (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    {u v : List A} (h : e396LiftPrimeProd π u = e396LiftPrimeProd π v) (a : A) :
    a ∈ u ↔ a ∈ v := by
  have he (l : List A) {n : ℕ} (hprod : e396LiftPrimeProd π l = n) :
      (l.map π).Perm n.primeFactorsList := by
    refine Nat.primeFactorsList_unique hprod ?_
    intro p h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact hp b
  have hperm := (he _ h).trans (he v rfl).symm
  simpa only [List.mem_map_of_injective hi] using (hperm.mem_iff (a := π a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_unique (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    {s t u v : List A} (hst : (s ++ t).Nodup) (huv : (u ++ v).Nodup)
    (h : e396LiftPrimeProd π s * e396LiftPrimeProd π v =
      e396LiftPrimeProd π t * e396LiftPrimeProd π u) :
    s.Perm u ∧ t.Perm v := by
  have hh : e396LiftPrimeProd π (s ++ v) = e396LiftPrimeProd π (t ++ u) := by
    simpa only [e396LiftPrimeProd,List.map_append,List.prod_append] using h
  obtain ⟨hs,ht,hd⟩ := List.nodup_append.mp hst
  obtain ⟨hu,hv,he⟩ := List.nodup_append.mp huv
  rw [List.perm_ext_iff_of_nodup hs hu,List.perm_ext_iff_of_nodup ht hv]
  have hc (a : A) : (a ∈ s ↔ a ∈ u) ∧ (a ∈ t ↔ a ∈ v) := by
    have h1 := e396LiftPrimeProd_mem hp hi hh a
    have h2 : a ∈ s → a ∉ t := fun ha hb => hd a ha a hb rfl
    have h3 : a ∈ u → a ∉ v := fun ha hb => he a ha a hb rfl
    rw [List.mem_append,List.mem_append] at h1
    tauto
  exact ⟨fun a => (hc a).1,fun a => (hc a).2⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftRational (π : A → ℕ) (w : E396LiftList A J) : ℚ :=
  (e396LiftPrimeProd π (w.map (fun a => a.2.1)):ℚ) / e396LiftPrimeProd π (w.map Prod.fst)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRational_ne (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hw : (e396LiftLetters w).Nodup) (hv : (e396LiftLetters v).Nodup)
    (hne : e396LiftRatio w ≠ e396LiftRatio v) :
    e396LiftRational π w ≠ e396LiftRational π v := by
  intro he
  unfold e396LiftRational at he
  have hh (u : List A) : (e396LiftPrimeProd π u:ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (e396LiftPrimeProd_pos hp u).ne'
  rw [div_eq_div_iff (hh _) (hh _)] at he
  obtain ⟨hl,hr⟩ := e396LiftPrimeProd_unique hp hi
    ((e396LiftLetters_perm w).nodup_iff.mp hw) ((e396LiftLetters_perm v).nodup_iff.mp hv)
    (by rw [mul_comm]; exact_mod_cast he.symm)
  exact hne (Prod.ext (Multiset.coe_eq_coe.mpr hl) (Multiset.coe_eq_coe.mpr hr))


                      
end

              
section
open Finset Matrix

variable {A J : Type} {π : A → ℕ} {w v : E396LiftList A J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_dvd (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (u : List A) (a : A) : π a ∣ e396LiftPrimeProd π u ↔ a ∈ u := by
  constructor
  · intro h
    obtain ⟨p,hp',ha⟩ := (hp a).prime.dvd_prod_iff.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp'
    rwa [hi ((Nat.prime_dvd_prime_iff_eq (hp a) (hp b)).mp ha)]
  exact fun h => List.dvd_prod (List.mem_map.mpr ⟨a,h,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPerm {s t : List A} (hs : s.Nodup) (ht : t.Nodup)
    (hl : s.length = t.length) (h : ∀ a ∈ s, a ∈ t) : s.Perm t := by
  classical
  have he : s.toFinset = t.toFinset := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      exact List.mem_toFinset.mpr (h a (List.mem_toFinset.mp ha))
    rw [List.toFinset_card_of_nodup ht,List.toFinset_card_of_nodup hs,hl]
  exact (List.perm_ext_iff_of_nodup hs ht).mpr (fun a =>
    by rw [← List.mem_toFinset,he,List.mem_toFinset])

                                                                    
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRational_witness (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hw : (e396LiftLetters w).Nodup) (hv : (e396LiftLetters v).Nodup)
    (hl : w.length = v.length) (hne : e396LiftRatio w ≠ e396LiftRatio v) :
    ∃ a : A, π a ∣ e396LiftPrimeProd π (w.map (fun b => b.2.1)) *
        e396LiftPrimeProd π (v.map Prod.fst) ∧
      ¬π a ∣ e396LiftPrimeProd π (w.map Prod.fst) *
        e396LiftPrimeProd π (v.map (fun b => b.2.1)) := by
  obtain ⟨hs,ht,hd⟩ := List.nodup_append.mp ((e396LiftLetters_perm w).nodup_iff.mp hw)
  obtain ⟨hu,hy,he⟩ := List.nodup_append.mp ((e396LiftLetters_perm v).nodup_iff.mp hv)
  by_contra! h
  have hh (a : A) : (a ∈ w.map (fun b => b.2.1) ∨ a ∈ v.map Prod.fst) →
      (a ∈ w.map Prod.fst ∨ a ∈ v.map (fun b => b.2.1)) := by
    simpa only [(hp a).dvd_mul,e396LiftPrimeProd_dvd hp hi] using (h a)
  apply hne
  refine Prod.ext (Multiset.coe_eq_coe.mpr (List.Perm.symm ?_)) (Multiset.coe_eq_coe.mpr ?_)
  · refine e396LiftPerm hu hs (by simp [hl]) (fun a ha => ?_)
    exact (hh a (Or.inr ha)).resolve_right (fun hb => he a ha a hb rfl)
  · refine e396LiftPerm ht hy (by simp [hl]) (fun a ha => ?_)
    exact (hh a (Or.inl ha)).resolve_left (fun hb => hd a hb a ha rfl)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftNumerator (π : A → ℕ) (w v : E396LiftList A J) : ℕ :=
  e396LiftPrimeProd π (w.map (fun b => b.2.1)) * e396LiftPrimeProd π (v.map Prod.fst)

variable {ι : Type} [Fintype ι] [LinearOrder ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftTriangular_unit {p : ℕ} (hp : p.Prime) (M : Matrix ι ι ℤ)
    (hu : ∀ i j, i < j → (p:ℤ) ∣ M i j) (hd : ∀ i, ¬ (p:ℤ) ∣ M i i) :
    ∃ B : Matrix ι ι ℤ, (∀ i j, M i j ≡ B i j [ZMOD p]) ∧ ¬(p:ℤ) ∣ B.det := by
  let B : Matrix ι ι ℤ := Matrix.of (fun i j => if i < j then 0 else M i j)
  have he (i j : ι) : B i j = if i < j then 0 else M i j := rfl
  have hb : B.IsLowerTriangular := by
    intro i j h
    exact (he i j).trans (ite_eq_left (show i < j from h))
  refine ⟨B,fun i j => ?_,?_⟩
  · rw [he]
    split_ifs with h
    · exact (hu i j h).modEq_zero_int
    exact Int.ModEq.refl _
  · rw [Matrix.det_of_isLowerTriangular _ hb]
    apply (Nat.prime_iff_prime_int.mp hp).not_dvd_finsetProd
    intro i _
    simpa only [he,lt_self_iff_false,ite_false] using hd i

                                                                       
                                                                       
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRatio_unit (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hw : (e396LiftLetters w).Nodup) (hv : (e396LiftLetters v).Nodup)
    (hl : w.length = v.length) (hne : e396LiftRatio w ≠ e396LiftRatio v)
    (M : Matrix ι ι ℤ)
    (hu : ∀ i j, i < j → (e396LiftNumerator π w v:ℤ) ∣ M i j)
    (hd : ∀ i, ∃ (b : ℤ) (k : ℕ), (∀ a, ¬(π a:ℤ) ∣ b) ∧
      M i i ≡ b * (e396LiftNumerator π v w:ℤ)^k [ZMOD e396LiftNumerator π w v]) :
    ∃ (p : ℕ) (B : Matrix ι ι ℤ), (∀ i j, M i j ≡ B i j [ZMOD p]) ∧ ¬(p:ℤ) ∣ B.det := by
  obtain ⟨a,ha,ha'⟩ := e396LiftRational_witness hp hi hw hv hl hne
  have hx : (π a:ℤ) ∣ (e396LiftNumerator π w v:ℤ) := by exact_mod_cast ha
  have hy : ¬ (π a:ℤ) ∣ (e396LiftNumerator π v w:ℤ) := by
    unfold e396LiftNumerator
    rw [mul_comm]
    exact_mod_cast ha'
  refine ⟨π a,e396LiftTriangular_unit (hp a) M (fun i j h => hx.trans (hu i j h)) ?_⟩
  intro i hii
  obtain ⟨b,k,hb,hm⟩ := hd i
  have ht := Int.modEq_zero_iff_dvd.mp ((hm.of_dvd hx).symm.trans hii.modEq_zero_int)
  have hpi := Nat.prime_iff_prime_int.mp (hp a)
  exact hy (hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd ht).resolve_left (hb a)))


                      
end

                
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)} 
    {H : E396LiftTransport G N} (F : H.Features I)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftDot (M : Matrix I I ℤ) (i : I) (z : I → ℚ) : ℚ :=
  ∑ j, (M i j:ℚ) * z j

                                                                   
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Features.Linear (f : E396LiftAction N) where
  scale : ℤ
  nz : scale ≠ 0
  left : Matrix I I ℤ
  right : Matrix I I ℤ
  rhs : I → ℤ
  equation : ∀ u v, H.clip u = 1 → H.clip v = 1 → ∀ i,
    (scale:ℚ) * (F.val (f.act v) i - F.val (f.correction H u) i) =
      e396LiftDot left i (F.val u) + e396LiftDot right i (F.val v) - rhs i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Features.residue (p : A) (z : N) (i : I) : ℤ :=
  e396LiftResidue (F.label p) (F.val z i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.dot_residue (M : Matrix I I ℤ) (i : I)
    {p : A} {z : N} (hz : z ∈ H.U p) :
    E396LiftRes (F.label p) (e396LiftDot M i (F.val z)) ((M *ᵥ F.residue p z) i) :=
  E396LiftRes.sum (F.primes p) univ fun j _ =>
    E396LiftRes.mul (F.primes p) (E396LiftRes.int (F.primes p) (M i j))
      (F.integral p z hz j).res

variable {F} {f : E396LiftAction N} (L : F.Linear f)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Linear.modeq {u v : N} {p : A}
    (hu : H.clip u = 1) (hv : H.clip v = 1) (h₁ : u ∈ H.U p) (h₂ : v ∈ H.U p)
    (hf : f.Regular (H.U p) (H.L p)) (h : f.Rel (H.L p) u v)
    (hb : H.clip (f.act v) = 1) (i : I) :
    (L.left *ᵥ F.residue p u) i + (L.right *ᵥ F.residue p v) i ≡ L.rhs i [ZMOD F.label p] := by
  have hp := F.primes p
  have hd := E396LiftRes.mul hp (E396LiftRes.int hp L.scale) (F.difference hf h hu h₂ hb i)
  rw [L.equation u v hu hv i,mul_zero] at hd
  have hc := E396LiftRes.add hp hd (E396LiftRes.int hp (L.rhs i))
  rw [sub_add_cancel,zero_add] at hc
  exact E396LiftRes.modeq hp (E396LiftRes.add hp (F.dot_residue _ _ h₁)
    (F.dot_residue _ _ h₂)) hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Linear.exact {u v : N}
    (hu : H.clip u = 1) (hv : H.clip v = 1) (hb : H.clip (f.act v) = 1)
    (h : ∀ i, e396LiftDot L.left i (F.val u) + e396LiftDot L.right i (F.val v) = L.rhs i) :
    f.act v = f.correction H u := by
  apply F.sep _ _ hb (E396LiftAction.correction_base hu)
  funext i
  have he := L.equation u v hu hv i
  rw [h i,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast L.nz))
end

                  
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)} 
    {H : E396LiftTransport G N} {F : H.Features I} {f : E396LiftAction N}
    (L : F.Linear f)

                                                                    
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.Features.Linear.pair (i : I) : Matrix (Option I) (Option I) ℤ :=
  Matrix.of fun j k => match j,k with
    | none,none => -L.rhs i
    | some a,none => L.left i a
    | none,some b => L.right i b
    | some _,some _ => 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Linear.pair_eval
    (i : I) (d e : ℤ) (x y : I → ℤ) :
    e396_bilinear (L.pair i) (e396_homogeneous d x) (e396_homogeneous e y) =
      (L.left *ᵥ x) i * e + (L.right *ᵥ y) i * d - L.rhs i * d * e := by
  simp only [e396_bilinear,Fintype.sum_option,pair,Matrix.of_apply,e396_homogeneous,
    zero_mul,sum_const_zero,add_zero,Matrix.mulVec,dotProduct,sum_mul]
  have h : (∑ j, L.right i j * d * y j) = ∑ j, L.right i j * y j * d :=
    sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [h]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Linear.pair_mod {p : A} {u v : N}
    (hu : H.clip u = 1) (hv : H.clip v = 1) (h₁ : u ∈ H.U p) (h₂ : v ∈ H.U p)
    (hf : f.Regular (H.U p) (H.L p)) (h : f.Rel (H.L p) u v)
    (hb : H.clip (f.act v) = 1) (i : I) :
    e396_bilinear (L.pair i) (e396_homogeneous 1 (F.residue p u))
      (e396_homogeneous 1 (F.residue p v)) ≡ 0 [ZMOD F.label p] := by
  simpa only [L.pair_eval,mul_one,sub_self] using
    (L.modeq hu hv h₁ h₂ hf h hb i).sub_right (L.rhs i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDot_coeff (A : Matrix I I ℤ) (x : E396Jet I) (i : I) :
    e396LiftDot A i x.coeff = ((A *ᵥ x.num) i:ℚ) / x.den := by
  simp only [e396LiftDot,E396Jet.coeff,Matrix.mulVec,dotProduct,Int.cast_sum,
    Int.cast_mul,Finset.sum_div,mul_div_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Linear.pair_exact {x y : E396Jet I}
    {u v : N} (hx : x.den ≠ 0) (hy : y.den ≠ 0)
    (hu : H.clip u = 1) (hv : H.clip v = 1) (hb : H.clip (f.act v) = 1)
    (he : F.val u = x.coeff) (he' : F.val v = y.coeff)
    (h : ∀ i, e396_bilinear (L.pair i) (e396_homogeneous x.den x.num)
      (e396_homogeneous y.den y.num) = 0) :
    f.act v = f.correction H u := by
  apply L.exact hu hv hb
  intro i
  rw [he,he',e396LiftDot_coeff,e396LiftDot_coeff]
  have hi := h i
  rw [L.pair_eval] at hi
  have ha : ((L.left *ᵥ x.num) i:ℚ) * y.den + ((L.right *ᵥ y.num) i:ℚ) * x.den =
      L.rhs i * (x.den:ℚ) * y.den := by exact_mod_cast sub_eq_zero.mp hi
  have hx' : (x.den:ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.den:ℚ) ≠ 0 := by exact_mod_cast hy
  field_simp
  linarith only [ha]
end

               
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)} 
    {H : E396LiftTransport G N} (F : H.Features I)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftUnit (q : I → ℚ) : Option I → ℚ
  | none => 1
  | some i => q i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftQuadratic (B : Matrix (Option I) (Option I) ℤ) (q : I → ℚ) : ℚ :=
  ∑ i, ∑ j, (B i j:ℚ) * e396LiftUnit q i * e396LiftUnit q j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.unit_res {p : A} {u : N} (hu : u ∈ H.U p)
    (i : Option I) :
    E396LiftRes (F.label p) (e396LiftUnit (F.val u) i)
      (e396_homogeneous 1 (F.residue p u) i) := by
  cases i with
  | none => simpa [e396LiftUnit,e396_homogeneous] using E396LiftRes.int (F.primes p) 1
  | some i => exact (F.integral p u hu i).res

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.quad_mod {p : A} {u : N} (hu : u ∈ H.U p)
    (B : Matrix (Option I) (Option I) ℤ) (h : e396LiftQuadratic B (F.val u) = 0) :
    e396_bilinear B (e396_homogeneous 1 (F.residue p u)) (e396_homogeneous 1 (F.residue p u))
      ≡ 0 [ZMOD F.label p] := by
  have hp := F.primes p
  have hd : E396LiftRes (F.label p) (e396LiftQuadratic B (F.val u))
      (e396_bilinear B (e396_homogeneous 1 (F.residue p u)) (e396_homogeneous 1 (F.residue p u))) :=
    E396LiftRes.sum hp univ fun i _ => E396LiftRes.sum hp univ fun j _ =>
      E396LiftRes.mul hp
        (E396LiftRes.mul hp (E396LiftRes.int hp _) (F.unit_res hu i)) (F.unit_res hu j)
  rw [h] at hd
  exact E396LiftRes.modeq hp hd (E396LiftRes.zero hp)

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftUnit_clear (x : E396Jet I) (hx : x.den ≠ 0) (i : Option I) :
    (x.den:ℚ) * e396LiftUnit x.coeff i = (e396_homogeneous x.den x.num i:ℚ) := by
  cases i with
  | none => simp [e396LiftUnit,e396_homogeneous]
  | some i =>
    simp only [e396LiftUnit,e396_homogeneous,E396Jet.coeff]
    exact mul_div_cancel₀ _ (by exact_mod_cast hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftQuadratic_clear (x : E396Jet I) (hx : x.den ≠ 0)
    (B : Matrix (Option I) (Option I) ℤ) :
    (x.den:ℚ)^2 * e396LiftQuadratic B x.coeff =
      (e396_bilinear B (e396_homogeneous x.den x.num) (e396_homogeneous x.den x.num):ℚ) := by
  simp only [e396LiftQuadratic,e396_bilinear,mul_sum,Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← e396LiftUnit_clear x hx i,← e396LiftUnit_clear x hx j]
  ring

                                                                
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Features.Checks (K : Type) where
  form : K → Matrix (Option I) (Option I) ℤ
  zero : ∀ u, H.clip u = 1 → ∀ k, e396LiftQuadratic (form k) (F.val u) = 0
  witness : ∀ q : I → ℚ, (∀ k, e396LiftQuadratic (form k) q = 0) →
    ∃ z, H.clip z = 1 ∧ F.val z = q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Features.decode (x : E396Jet I) : N := by
  classical
  exact if h : ∃ z, H.clip z = 1 ∧ F.val z = x.coeff then h.choose else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.decode_base (x : E396Jet I) : H.clip (F.decode x) = 1 := by
  unfold decode
  split
  · next h => exact h.choose_spec.1
  · exact map_one _

variable {F} {K : Type} (P : F.Checks K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Checks.recognize (x : E396Jet I) (hx : x.den ≠ 0)
    (h : ∀ k, e396_bilinear (P.form k) (e396_homogeneous x.den x.num)
      (e396_homogeneous x.den x.num) = 0) : F.val (F.decode x) = x.coeff := by
  have hw := P.witness x.coeff fun k => by
    have hc := e396LiftQuadratic_clear x hx (P.form k)
    rw [h k,Int.cast_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (by exact_mod_cast hx))
  unfold E396LiftTransport.Features.decode
  rw [dite_eq_left hw]
  exact hw.choose_spec.2
end

                 
section
open Finset Matrix
open scoped Matrix

variable {V A J C ι κ : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
    [Fintype V] [Fintype ι] [DecidableEq ι] (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftLaw.loop (D : ℕ) (x : V) (w v : E396LiftList A J) : Prop :=
  w.length = D ∧ v.length = D ∧ G.walk univ x w ∧ G.walk univ x v ∧
  (e396LiftLetters w).Nodup ∧ (e396LiftLetters v).Nodup ∧
  G.finish x w = G.finish x v ∧ e396LiftRatio w ≠ e396LiftRatio v

                                                                    
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.JetSystems (ι κ : Type) [Fintype ι] [DecidableEq ι] (D r : ℕ) where
  label : A → ℕ
  inj : Function.Injective label
  lower : ℕ
  pos : 0 < lower
  primes : ∀ a, (label a).Prime ∧ lower ≤ label a
  size : ℤ
  cost : ℤ
  enough : e396_edge_height (Fintype.card ι) cost (e396_jet_height (Fintype.card ι) size) <
    ((lower^r:ℕ):ℤ)
  chart : V → A → C → ι → ℤ
  mat : V → E396LiftList A J → E396LiftList A J → Matrix ι ι ℤ
  rhs : V → E396LiftList A J → E396LiftList A J → ι → ℤ
  eqn : V → E396LiftLabel A J → κ → Matrix (Option ι) (Option ι) ℤ
  small : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v →
    (∀ i j, |mat x w v i j| ≤ size) ∧ (∀ i, |rhs x w v i| ≤ size)
  unit : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v →
    ∃ (p : ℕ) (B : Matrix ι ι ℤ), (∀ i j, mat x w v i j ≡ B i j [ZMOD p]) ∧ ¬(p:ℤ) ∣ B.det
  close : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v →
    ∀ p, p ∉ e396LiftLetters w → p ∉ e396LiftLetters v →
    ∀ c d, R.legal x p c → R.legal (G.finish x w) p d →
      R.compat x w p c d → R.compat x v p c d →
      ∀ i, (mat x w v *ᵥ chart x p c) i ≡ rhs x w v i [ZMOD label p]
  short : ∀ x a, G.ok x a → ∀ k i j, |eqn x a k i j| ≤ cost
  local_eq : ∀ x a, G.ok x a → ∀ p, p ∉ e396LiftLetters [a] →
    ∀ c d, R.legal x p c → R.legal (G.step x a) p d → R.compat x [a] p c d →
    ∀ k, e396_bilinear (eqn x a k) (e396_homogeneous 1 (chart x p c))
      (e396_homogeneous 1 (chart (G.step x a) p d)) ≡ 0 [ZMOD label p]


variable {R : E396LiftLaw G C} {D r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.JetSystems.terminal (H : R.JetSystems ι κ D r) :
    R.Terminal (E396Jet ι) D r where
  solve x w v := e396_solve_jet (H.mat x w v) (H.rhs x w v)
  legal _ z := z.den ≠ 0 ∧ z.bound (e396_jet_height (Fintype.card ι) H.size)
  agree x p c z := E396Jet.agrees (H.label p) (H.chart x p c) z
  edge x a y z := ∀ k, e396_bilinear (H.eqn x a k)
    (e396_homogeneous y.den y.num) (e396_homogeneous z.den z.num) = 0
  solve_ok := by
    intro x w v hw hv hw' hv' hwn hvn hxy hr
    have hc : E396LiftLaw.loop (G:=G) D x w v := ⟨hw,hv,hw',hv',hwn,hvn,hxy,hr⟩
    obtain ⟨p,B,he,hb⟩ := H.unit x w v hc
    obtain ⟨hh,h'⟩ := H.small x w v hc
    exact ⟨⟨e396_det_nz_of_mod he hb,e396_solve_jet_bound hh h'⟩,∅,by simp,
      fun p _ h1 h2 c d h3 h4 h5 h6 =>
        e396_solve_jet_agrees (H.close x w v hc p h1 h2 c d h3 h4 h5 h6)⟩

  edge_ok := by
    classical
    intro x a y z ha hy hz S hS hp k
    refine e396_edge_exact (S:=S.image H.label) ?_ ?_ hy.2 hz.2 (H.short _ _ ha k) H.pos
      (hS.trans_eq (card_image_of_injective S H.inj).symm) H.enough
    · intro p h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact H.primes i
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hl,c,d,hc,hd,he,h₁,h₂⟩ := hp i hi
      exact ⟨_,_,h₁,h₂,H.local_eq x a ha i hl c d hc hd he k⟩
end

                  
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {F : H.Features I} {K : Type} (P : F.Checks K)
    [Fintype V] [LinearOrder I]

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.path_singleton (H : E396LiftTransport G N) (x : V)
    (a : E396LiftLabel A J) : H.path x [a] = H.edge x a := by
  simp only [path,E396LiftAction.empty,E396LiftAction.join,map_one,one_mul]
  rfl

                                                                 
                                                                          
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Features.Checks.Recovery (D r M : ℕ) where
  size : ℤ
  cost : ℤ
  enough : e396_edge_height (Fintype.card I) cost (e396_jet_height (Fintype.card I) size) <
    ((M^r:ℕ):ℤ)
  positive : 0 < M
  lower : ∀ a, M ≤ F.label a
  loop : ∀ x w v, F.Linear (H.Loop x w v)
  edge : ∀ x a, F.Linear (H.edge x a)
  small : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v →
    (∀ i j, |((loop x w v).left + (loop x w v).right) i j| ≤ size) ∧
    (∀ i, |(loop x w v).rhs i| ≤ size)
  upper : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v → ∀ i j, i < j →
    (e396LiftNumerator F.label w v:ℤ) ∣ ((loop x w v).left + (loop x w v).right) i j
  diag : ∀ x w v, E396LiftLaw.loop (G:=G) D x w v → ∀ i, ∃ (b : ℤ) (k : ℕ),
    (∀ a, ¬(F.label a:ℤ) ∣ b) ∧
    ((loop x w v).left + (loop x w v).right) i i ≡ b * (e396LiftNumerator F.label v w:ℤ)^k
      [ZMOD e396LiftNumerator F.label w v]
  bounded : ∀ x a, G.ok x a → ∀ i j k, |((edge x a).pair i) j k| ≤ cost
  check : ∀ k i j, |P.form k i j| ≤ cost

variable {P} {D r M : ℕ} (R : P.Recovery D r M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Features.Checks.Recovery.systems :
    H.law.JetSystems I I D r where
  label := F.label
  inj := F.hinj
  lower := M
  pos := R.positive
  primes := fun p => ⟨F.primes p,R.lower p⟩
  size := R.size
  cost := R.cost
  enough := R.enough
  chart _ := F.residue
  mat x w v := (R.loop x w v).left + (R.loop x w v).right
  rhs x w v := (R.loop x w v).rhs
  eqn x a := (R.edge x a).pair
  small := R.small
  unit := by
    intro x w v h
    have h₀ := h
    obtain ⟨hw,hv,_,_,hw',hv',_,hne⟩ := h₀
    exact e396LiftRatio_unit F.primes F.hinj hw' hv' (hw.trans hv.symm) hne _
      (R.upper x w v h) (R.diag x w v h)
  close := by
    intro x w v _ p hp hq c d hc _ hw hv i
    rw [Matrix.add_mulVec,Pi.add_apply]
    exact (R.loop x w v).modeq hc.2 hc.2 hc.1 hc.1
      ((H.reg_path hw.1 hp).join (H.reg_path hv.1 hq).back) (H.loop_rel hw hv)
      ((F.loop_base hw.1 hv.1 c).mp hc.2) i
  short := R.bounded
  local_eq := by
    intro x a ha p hp c d hc hd he i
    have hr := H.reg_path he.1 hp
    have ht := he.2.2
    rw [H.path_singleton] at hr ht
    exact (R.edge x a).pair_mod hc.2 hd.2 hc.1 hd.1 hr ht ((F.base x a ha d).mp hd.2) i
end

                         
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {F : H.Features I} {K : Type} {P : F.Checks K}
    [Fintype V] [LinearOrder I] {D r M : ℕ} (R : P.Recovery D r M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Checks.Recovery.validate_many (x : E396Jet I)
    (hx : x.den ≠ 0) (hb : x.bound (e396_jet_height (Fintype.card I) R.size))
    (S : Finset A) (hs : r ≤ S.card)
    (hv : ∀ p ∈ S, ∃ c ∈ H.U p, H.clip c = 1 ∧ E396Jet.agrees (F.label p) (F.residue p c) x) :
    F.val (F.decode x) = x.coeff := by
  refine P.recognize x hx fun k => ?_
  refine e396_edge_exact (S:=S.image F.label) ?_ ?_ hb hb (R.check k) R.positive
    (hs.trans_eq (card_image_of_injective S F.hinj).symm) R.enough
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨F.primes i,R.lower i⟩
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨c,hc,hz,he⟩ := hv i hi
    exact ⟨_,_,he,he,F.quad_mod hc _ (P.zero c hz k)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Features.Checks.Recovery.terminal :
    H.law.Terminal (E396Jet I) D r where
  solve := R.systems.terminal.solve
  legal := R.systems.terminal.legal
  agree := R.systems.terminal.agree
  edge x a y z := F.val (F.decode y) = y.coeff ∧ F.val (F.decode z) = z.coeff ∧
    (H.edge x a).act (F.decode z) = (H.edge x a).correction H (F.decode y)
  solve_ok := R.systems.terminal.solve_ok
  edge_ok := by
    intro x a y z ha hy hz S hS hp
    have he := R.systems.terminal.edge_ok x a y z ha hy hz S hS hp
    have hu := R.validate_many y hy.1 hy.2 S hS fun p h => by
      obtain ⟨_,c,_,hc,_,_,h₁,_⟩ := hp p h
      exact ⟨c,hc.1,hc.2,h₁⟩
    have hv := R.validate_many z hz.1 hz.2 S hS fun p h => by
      obtain ⟨_,_,d,_,hd,_,_,h₂⟩ := hp p h
      exact ⟨d,hd.1,hd.2,h₂⟩
    exact ⟨hu,hv,(R.edge x a).pair_exact hy.1 hz.1 (F.decode_base y) (F.decode_base z)
      ((F.base x a ha _).mp (F.decode_base z)) hu hv he⟩
end

                  
section
variable {ι : Type} (G : E396Nil ι)

                                                                
                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.layer_left (x u v : ι → ℝ) (i : ι)
    (h : ∀ j, G.w j < G.w i → u j = v j) :
    G.mul x u i - G.mul x v i = u i - v i := by
  let z := u - v
  have hz : ∀ j, G.w j < G.w i → z j = 0 := by
    intro j hj
    exact sub_eq_zero.mpr (h j hj)
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    (Sum.elim x v) (Sum.elim (0 : ι → ℝ) z)
    (by rintro (j|j) hj; rfl; exact hz j hj)
  change G.mul (x+0) (v+z) i = G.mul x v i + (G.mul 0 z i - G.mul 0 0 i) at he
  rw [G.zero_mul,G.zero_mul,add_zero,show v+z = u by unfold z; abel] at he
  change _ = _ + (u i - v i - 0) at he
  linarith only [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.layer_right (u v y : ι → ℝ) (i : ι)
    (h : ∀ j, G.w j < G.w i → u j = v j) :
    G.mul u y i - G.mul v y i = u i - v i := by
  let z := u - v
  have hz : ∀ j, G.w j < G.w i → z j = 0 := by
    intro j hj
    exact sub_eq_zero.mpr (h j hj)
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    (Sum.elim v y) (Sum.elim z (0 : ι → ℝ))
    (by rintro (j|j) hj; exact hz j hj; rfl)
  change G.mul (v+z) (y+0) i = G.mul v y i + (G.mul z 0 i - G.mul 0 0 i) at he
  rw [G.mul_zero,G.mul_zero,add_zero,show v+z = u by unfold z; abel] at he
  change _ = _ + (u i - v i - 0) at he
  linarith only [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.layer_move (x u v y : ι → ℝ) (i : ι)
    (h : ∀ j, G.w j < G.w i → u j = v j) :
    G.mul x (G.mul u y) i - G.mul x (G.mul v y) i = u i - v i := by
  refine (G.layer_left x _ _ i ?_).trans (G.layer_right _ _ _ i h)
  intro j hj
  apply sub_eq_zero.mp
  rw [G.layer_right _ _ _ _ (fun k hk => h k (hk.trans hj)),h j hj,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.layer_conjugate (x u v : ι → ℝ) (i : ι)
    (h : ∀ j, G.w j < G.w i → u j = v j) :
    G.mul (G.inv x) (G.mul (G.mul u (G.inv v)) x) i = u i - v i := by
  rw [G.assoc u]
  have he := G.layer_move (G.inv x) u v (G.mul (G.inv v) x) i h
  rw [G.mul_inv_cancel,G.inv_mul,Pi.zero_apply,sub_zero] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.layer_separate (x u v e f : ι → ℝ) (i : ι)
    (h : ∀ j, G.w j < G.w i → u j = v j)
    (he : G.mul e (G.mul x u) = G.mul f (G.mul x v)) :
    u i - v i = f i - e i := by
  have hh := G.layer_move (G.mul e x) u v (G.inv (G.mul x v)) i h
  rw [← G.assoc,← G.assoc,G.assoc e x u,G.assoc e x v,he,
    G.mul_inv_right,G.mul_inv_right] at hh
  exact hh.symm
end

                     
section
open Finset Polynomial
variable {V A J N : Type} [Group N] {G : E396LiftGraph V (E396LiftLabel A J)}
    {n k M : ℕ} (H : E396LiftTransport G N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftEval (coord : N → Fin n → Polynomial ℚ) (z : N) (x : ℚ) (i : Fin n) : ℝ :=
  ↑((coord z i).eval x : ℚ)

                                                              
                                                              
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Coordinates (n k M : ℕ) where
  group : E396Nil (Fin n)
  ordered : Monotone group.w
  label : A → ℕ
  hinj : Function.Injective label
  primes : ∀ p, (label p).Prime ∧ M ≤ label p
  coord : N → Fin n → Polynomial ℚ
  sep : Function.Injective coord
  degree : ∀ z i, (coord z i).natDegree ≤ k
  one : ∀ x, e396LiftEval coord 1 x = 0
  mul : ∀ u v x, e396LiftEval coord (u*v) x =
    group.mul (e396LiftEval coord u x) (e396LiftEval coord v x)
  inv : ∀ u x, e396LiftEval coord u⁻¹ x = group.inv (e396LiftEval coord u x)
  strong : ∀ p, ∀ z ∈ H.L p, ∀ i j, 0 < j → ∀ D : ℕ, ∀ m : ℤ,
    (m:ℚ) = D * (coord z i).coeff j → (label p:ℤ) ∣ m

variable {H} (C : H.Coordinates n k M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.before (u v : N) (i : Fin n)
    (h : ∀ j < i, C.coord u j = C.coord v j) (x : ℚ) :
    ∀ j, C.group.w j < C.group.w i → e396LiftEval C.coord u x j = e396LiftEval C.coord v x j := by
  intro j hj
  have hh : j < i := lt_of_not_ge fun he => hj.not_ge (C.ordered he)
  simp only [e396LiftEval,h _ hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.conjugate (u v z : N) (i : Fin n)
    (h : ∀ j < i, C.coord u j = C.coord v j) :
    C.coord (z⁻¹ * (u * v⁻¹) * z) i = C.coord u i - C.coord v i := by
  apply Polynomial.funext
  intro x
  have he : e396LiftEval C.coord (z⁻¹ * (u * v⁻¹) * z) x i =
      e396LiftEval C.coord u x i - e396LiftEval C.coord v x i := by
    rw [mul_assoc, C.mul,C.mul,C.mul,C.inv,C.inv]
    exact C.group.layer_conjugate _ _ _ i (C.before u v i h x)
  rw [eval_sub]
  unfold e396LiftEval at he
  exact_mod_cast he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.real_bound (u v : N) (i : Fin n)
    (h : ∀ j < i, C.coord u j = C.coord v j) (x b : ℚ)
    (a e f : Fin n → ℝ)
    (he : C.group.mul e (C.group.mul a (e396LiftEval C.coord u x)) =
      C.group.mul f (C.group.mul a (e396LiftEval C.coord v x)))
    (hb : |e i| ≤ (b:ℝ)/2) (hb' : |f i| ≤ (b:ℝ)/2) :
    |(C.coord u i - C.coord v i).eval x| ≤ b := by
  have hh : |e396LiftEval C.coord u x i - e396LiftEval C.coord v x i| ≤ (b:ℝ) := by
    rw [C.group.layer_separate a _ _ e f i (C.before u v i h x) he]
    exact (abs_sub _ _).trans (by linarith only [hb,hb'])
  unfold e396LiftEval at hh
  rw [eval_sub]
  exact_mod_cast hh
end

                
section
open Polynomial Finset

                                                                     
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gap_congruent {S : Finset ℕ} {P Q : Polynomial ℚ}
    {B : ℚ} {m L : ℕ} {a b : ℤ} (hb : 0 ≤ B)
    (hp : ∀ p ∈ S, Nat.Prime p) (hg : e396_poly_gap (P-Q) B S)
    (hm : 0 < m) (ha : (a:ℚ) = m * P.coeff 0) (hc : (b:ℚ) = m * Q.coeff 0)
    (hL : (m:ℚ) * B < L) (he : (a : ZMod L) = b) : P = Q := by
  obtain ⟨h,h'⟩ := hg.constantForm hb hp
  have hh : ((a-b:ℤ):ℚ) = m * (P-Q).coeff 0 := by
    rw [Int.cast_sub,ha,hc,coeff_sub,mul_sub]
  have hlt : |((a-b:ℤ):ℚ)| < L := by
    rw [hh,abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_lt hL
  have hz : (L:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have he' : a-b = 0 := by
    by_contra hn
    have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hz)
    rw [Int.natAbs_natCast] at ht
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hlt
    exact hlt.not_ge (by exact_mod_cast ht)
  rw [he',Int.cast_zero] at hh
  have hn := (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
  rw [hn,map_zero] at h
  exact sub_eq_zero.mp h

variable {V A J C K : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
    [Fintype V] [DecidableEq A] (R : E396LiftLaw G C)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_key (f : V → E396LiftList A J → E396LiftList A J → E396LiftList A J → K)
    {t : ℕ} (w : E396LiftList A J) (d : e396_liftData V A J t) :=
  f d.1 w (List.ofFn d.2.2.1) (List.ofFn d.2.2.2)


                                                                      
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftLaw.PolyComparison (K : Type) (n T B : ℕ) (cost : ℕ → ℕ) where
  key : V → E396LiftList A J → E396LiftList A J → E396LiftList A J → K
  den : K → Finset A
  poly : K → Fin n → Polynomial ℚ
  tags : ℕ → ℕ
  L : ℕ → ℕ
  m : ℕ → ℕ
  bound : ℕ → ℚ
  positive : ∀ t, T ≤ t → 0 < m t ∧ 0 ≤ bound t ∧ (m t:ℚ) * bound t < L t
  budget : ∀ t, T ≤ t → tags t * L t ^ n ≤ cost t
  tag : ∀ t, K → V × Fin (tags t)
  const : ℕ → K → Fin n → ℤ
  zero : ∀ t, T ≤ t → ∀ (Q : R.Chart) w, List.length w ≤ t →
    ∀ d : e396_liftData V A J t, R.triple Q w d → ∀ i,
      (const t (e396_lift_key key w d) i:ℚ) =
        m t * (poly (e396_lift_key key w d) i).coeff 0
  gap : ∀ (t : ℕ) (Q : R.Chart), T ≤ t →
    (t = T ∨ B * t ≤ 2 * Q.slots.card) →
    ∀ (w : E396LiftList A J), w.length ≤ t →
    ∀ d e : e396_liftData V A J t, R.triple Q w d → R.triple Q w e → e396_liftSame d e →
    tag t (e396_lift_key key w d) = tag t (e396_lift_key key w e) → ∀ i : Fin n,
    (∀ j < i, poly (e396_lift_key key w d) j = poly (e396_lift_key key w e) j) →
    ∃ S, (∀ p ∈ S, Nat.Prime p) ∧ e396_poly_gap
      (poly (e396_lift_key key w d) i - poly (e396_lift_key key w e) i) (bound t) S
  sep : ∀ (t : ℕ) (Q : R.Chart), T ≤ t →
    ∀ (w : E396LiftList A J), w.length ≤ t →
    ∀ d e : e396_liftData V A J t, R.triple Q w d → R.triple Q w e → e396_liftSame d e →
    tag t (e396_lift_key key w d) = tag t (e396_lift_key key w e) →
    poly (e396_lift_key key w d) = poly (e396_lift_key key w e) →
    e396_lift_key key w d = e396_lift_key key w e

  start : ∀ x y w u v, G.walk univ x u → G.walk univ y u →
    key x w u v = key y w u v → x = y
  support : ∀ x w u v, G.walk univ x w → G.walk univ x u →
    G.walk univ (G.finish x w) v → ∀ p ∈ den (key x w u v),
    p ∈ e396LiftLetters u ∨ p ∈ e396LiftLetters v ∨ p ∈ e396LiftLetters w
  cancel : ∀ x w u v p, G.walk univ x w → G.walk univ x u →
    G.walk univ (G.finish x w) v → (e396LiftLetters u).Nodup → (e396LiftLetters v).Nodup →
    p ∈ u.map (fun a => a.2.1) → p ∈ v.map (fun a => a.2.1) →
    p ∉ e396LiftLetters w → p ∉ den (key x w u v) →
    R.compat x w p (R.side x u p) (R.side (G.finish x w) v p)


variable {R : E396LiftLaw G C} {n T B : ℕ} {cost : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.PolyComparison.code (H : R.PolyComparison K n T B cost)
    (t : ℕ) (k : K) : (V × Fin (H.tags t)) × (Fin n → ZMod (H.L t)) :=
  (H.tag t k,fun i => (H.const t k i : ZMod (H.L t)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.PolyComparison.inj (H : R.PolyComparison K n T B cost)
    {t : ℕ} {Q : R.Chart} (ht : T ≤ t) (hB : t = T ∨ B * t ≤ 2 * Q.slots.card)
    {w : E396LiftList A J} (hw : w.length ≤ t) {d e : e396_liftData V A J t}
    (hd : R.triple Q w d) (he : R.triple Q w e) (hr : e396_liftSame d e)
    (hc : H.code t (e396_lift_key H.key w d) = H.code t (e396_lift_key H.key w e)) :
    e396_lift_key H.key w d = e396_lift_key H.key w e := by
  obtain ⟨hm,hb,hl⟩ := H.positive t ht
  have ha := congrArg Prod.fst hc
  apply H.sep t Q ht w hw d e hd he hr ha
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨S,hS,hg⟩ := H.gap t Q ht hB w hw d e hd he hr ha i ih
    exact e396_gap_congruent hb hS hg hm (H.zero t ht Q w hw d hd i)
      (H.zero t ht Q w hw e he i) hl (congrFun (congrArg Prod.snd hc) i)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftLaw.PolyComparison.toComparison [DecidableEq K]
    (H : R.PolyComparison K n T B cost) : R.Comparison K T B cost where
  key := H.key
  den := H.den
  start := H.start
  support := H.support
  cancel := H.cancel
  count := by
    classical
    intro t Q ht hB w hw S hs he
    let Y := S.image (e396_lift_key H.key w)
    have hi : Set.InjOn (H.code t) (Y : Set K) := by
      intro a ha b hb hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      obtain ⟨e,he',rfl⟩ := mem_image.mp hb
      exact H.inj ht hB hw (hs d hd) (hs e he') (he d hd e he') hc
    have hu := H.positive t ht
    have hp : 0 < (H.L t:ℚ) := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hu.2.1) hu.2.2
    haveI : NeZero (H.L t) := ⟨(show 0 < H.L t by exact_mod_cast hp).ne'⟩
    change Y.card ≤ _
    rw [← card_image_of_injOn hi]
    refine (card_le_univ _).trans ?_
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,mul_assoc]
    exact Nat.mul_le_mul_left _ (H.budget t ht)
end

                
section
open Finset

variable {V A J N : Type} [Group N] {G : E396LiftGraph V (E396LiftLabel A J)}
    {n k M T B t : ℕ} {cost : ℕ → ℕ} {H : E396LiftTransport G N}
    [Fintype V] [DecidableEq A] (C : H.Coordinates n k M)

                                                                      
                                                                    
                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftTransport.Coordinates.Sample (T B : ℕ) (cost : ℕ → ℕ) where
  power : ℕ
  batch : 12*power ≤ B
  min : 0 < M
  tags : ℕ → ℕ
  tag : ∀ t, E396LiftKey V N → Fin (tags t)
  L : ℕ → ℕ
  m : ℕ → ℕ
  bound : ℕ → ℚ
  start : V → ℚ
  stride : V → ℚ
  wide : ∀ x, 1 ≤ stride x ∧ (M:ℚ)^(3*power*T) ≤ stride x
  positive : ∀ t, T ≤ t → 0 < m t ∧ 0 ≤ bound t ∧ (m t:ℚ) * bound t < L t
  budget : ∀ t, T ≤ t → tags t * L t ^ n ≤ cost t
  size : ∀ t, T ≤ t → 2^k * bound t < (M:ℚ)^(power*t)
  lhs : V → ℚ → Fin n → ℝ
  rhs : V → (N ≃* N) → ℚ → Fin n → ℝ
  codes : ∀ t, T ≤ t → ∀ (Q : H.law.Chart) w, List.length w ≤ t →
    ∀ d e : e396_liftData V A J t, H.law.triple Q w d → H.law.triple Q w e →
      e396_liftSame d e → (H.cross w d).1 = (H.cross w e).1 →
      tag t (H.cross w d) = tag t (H.cross w e) →
      (H.cross w d).2.1 = (H.cross w e).2.1 ∧
        (H.cross w d).2.2.act = (H.cross w e).2.2.act
  zero : ∀ t, T ≤ t → ∀ (Q : H.law.Chart) w, List.length w ≤ t →
    ∀ d : e396_liftData V A J t, H.law.triple Q w d → ∀ i, ∃ z : ℤ,
      (z:ℚ) = m t * (C.coord (H.cross w d).2.2.factor i).coeff 0
  clear : ∀ t, T ≤ t → ∀ (Q : H.law.Chart) w, List.length w ≤ t →
    ∀ d : e396_liftData V A J t, H.law.triple Q w d → ∀ i,
    ∃ D : ℕ, 0 < D ∧ D ≤ M^(power*t) ∧ ∀ j, 0 < j → j ≤ k → ∃ z : ℤ,
      (z:ℚ) = D * (C.coord (H.cross w d).2.2.factor i).coeff j
  real : ∀ t, T ≤ t → ∀ (Q : H.law.Chart) w, List.length w ≤ t →
    ∀ d : e396_liftData V A J t, H.law.triple Q w d → ∀ j : ℕ, j ≤ k →
    let K := H.cross w d
    let x := start K.1 + stride K.1 * j
    ∃ e : Fin n → ℝ, (∀ i, |e i| ≤ (bound t:ℝ)/2) ∧
      lhs K.1 x = C.group.mul e
        (C.group.mul (rhs K.2.1 K.2.2.act x) (e396LiftEval C.coord K.2.2.factor x))

variable {C} (S : C.Sample T B cost)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Sample.height {D E : ℕ} (ht : T ≤ t)
    (hD : 0 < D) (hE : 0 < E) (hd : D ≤ M^(S.power*t)) (he : E ≤ M^(S.power*t)) :
    ((D*E:ℕ):ℚ) * (2^k * S.bound t) < (M:ℚ)^(3*S.power*t) := by
  let m := (M:ℚ)^(S.power*t)
  have hD' : (D:ℚ) ≤ m := by unfold m; exact_mod_cast hd
  have hE' : (E:ℚ) ≤ m := by unfold m; exact_mod_cast he
  rw [Nat.cast_mul]
  have h' := mul_lt_mul_of_pos_left (S.size t ht) (by positivity : 0 < (D:ℚ)*E)
  refine h'.trans_le ?_
  rw [mul_assoc (3:ℕ),mul_comm 3,pow_mul (M:ℚ) (S.power*t) 3]
  change D * (E:ℚ) * m ≤ m^3
  rw [pow_succ,sq]
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans hD'
  exact mul_le_mul_of_nonneg_right (mul_le_mul hD' hE' (by positivity) hm) hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Sample.separate
    {Q : H.law.Chart} {w : E396LiftList A J} {d e : e396_liftData V A J t}
    (ht : T ≤ t) (hw : w.length ≤ t)
    (hd : H.law.triple Q w d) (he : H.law.triple Q w e)
    (hx : (H.cross w d).1 = (H.cross w e).1)
    (hy : (H.cross w d).2.1 = (H.cross w e).2.1)
    (ha : (H.cross w d).2.2.act = (H.cross w e).2.2.act)
    (i : Fin n) (hl : ∀ j < i,
      C.coord (H.cross w d).2.2.factor j = C.coord (H.cross w e).2.2.factor j)
    (j : ℕ) (hj : j ≤ k) :
    |(C.coord (H.cross w d).2.2.factor i - C.coord (H.cross w e).2.2.factor i).eval
      (S.start (H.cross w d).1 + S.stride (H.cross w d).1 * j)| ≤ S.bound t := by
  obtain ⟨f,hf,hf'⟩ := S.real t ht Q w hw d hd j hj
  obtain ⟨g,hg,hg'⟩ := S.real t ht Q w hw e he j hj
  rw [← hx,← hy,← ha] at hg'
  exact C.real_bound _ _ _ hl _ _ _ f g (hf'.symm.trans hg') (hf i) (hg i)


variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Coordinates.Sample.gap
    {Q : H.law.Chart} {w : E396LiftList A J} {d e : e396_liftData V A J t}
    (ht : T ≤ t) (hB : t = T ∨ B*t ≤ 2*Q.slots.card) (hw : w.length ≤ t)
    (hd : H.law.triple Q w d) (he : H.law.triple Q w e)
    (hx : (H.cross w d).1 = (H.cross w e).1)
    (hy : (H.cross w d).2.1 = (H.cross w e).2.1)
    (ha : (H.cross w d).2.2.act = (H.cross w e).2.2.act)
    (i : Fin n) (hl : ∀ j < i,
      C.coord (H.cross w d).2.2.factor j = C.coord (H.cross w e).2.2.factor j) :
    ∃ V, (∀ p ∈ V, Nat.Prime p) ∧ e396_poly_gap
      (C.coord (H.cross w d).2.2.factor i - C.coord (H.cross w e).2.2.factor i)
      (S.bound t) V := by
  obtain ⟨D,hD,hd',hz⟩ := S.clear t ht Q w hw d hd i
  obtain ⟨E,hE,he',hy'⟩ := S.clear t ht Q w hw e he i
  refine H.law.poly_gap_of_triples hd he hB (r:=3*S.power)
    (by linarith only [S.batch]) S.min C.label C.hinj C.primes (Nat.mul_pos hD hE)
    (S.wide _).1 (Polynomial.natDegree_sub_le _ _ |>.trans
      (max_le (C.degree _ _) (C.degree _ _)))
    (S.separate ht hw hd he hx hy ha i hl)
    (S.height ht hD hE hd' he') (fun _ => (S.wide _).2) ?_
  intro j hj hk
  obtain ⟨z,hz'⟩ := hz j hj hk
  obtain ⟨y,hy''⟩ := hy' j hj hk
  have hh : ((z * E - y * D : ℤ):ℚ) = (D*E:ℕ) *
      (C.coord (H.cross w d).2.2.factor i - C.coord (H.cross w e).2.2.factor i).coeff j := by
    push_cast
    rw [hz',hy'',Polynomial.coeff_sub]
    ring
  refine ⟨_,hh,?_⟩
  intro p h₁ h₂
  obtain ⟨u,hu⟩ := H.cross_difference h₁ h₂ hx hy ha
  exact C.strong p _ hu i j hj _ _ (by rw [C.conjugate _ _ u i hl]; exact hh)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftTransport.Coordinates.Sample.toPoly :
    H.law.PolyComparison (E396LiftKey V N) n T B cost where
  key := H.key
  den := H.den
  poly z := C.coord z.2.2.factor
  tags := S.tags
  L := S.L
  m := S.m
  bound := S.bound
  positive := S.positive
  budget := S.budget
  tag t z := (z.1,S.tag t z)
  const t z i := ⌊(S.m t:ℚ) * (C.coord z.2.2.factor i).coeff 0⌋
  zero := by
    intro t ht Q w hw d hd i
    obtain ⟨z,hz⟩ := S.zero t ht Q w hw d hd i
    change (↑⌊(S.m t:ℚ) * (C.coord (H.cross w d).2.2.factor i).coeff 0⌋:ℚ) = _
    rw [← hz,Int.floor_intCast]
    exact hz
  gap := by
    intro t Q ht hB w hw d e hd he hr htag i hl
    have hx : (H.cross w d).1 = (H.cross w e).1 := (Prod.mk.inj htag).1
    obtain ⟨hy,ha⟩ := S.codes t ht Q w hw d e hd he hr hx (Prod.mk.inj htag).2
    exact S.gap ht hB hw hd he hx hy ha i hl
  sep := by
    intro t Q ht w hw d e hd he hr htag heq
    have hx : (H.cross w d).1 = (H.cross w e).1 := (Prod.mk.inj htag).1
    obtain ⟨hy,ha⟩ := S.codes t ht Q w hw d e hd he hr hx (Prod.mk.inj htag).2
    have hz : (H.cross w d).2.2.factor = (H.cross w e).2.2.factor :=
      C.sep heq
    refine Prod.ext hx (Prod.ext hy ?_)
    exact congrArg₂ E396LiftAction.mk ha hz
  start := H.start
  support := H.support
  cancel := H.cancel
end

                  
section
open Finset Matrix
open scoped Matrix

variable {V A J N I : Type} [Group N] [Fintype I] {G : E396LiftGraph V (E396LiftLabel A J)}
    {H : E396LiftTransport G N} {F : H.Features I} {K : Type} {P : F.Checks K}
    [Fintype V] [LinearOrder I] {D r M : ℕ} (R : P.Recovery D r M)
    [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
    {T Z X n k M' : ℕ} {σ η δ : ℝ} {cost : ℕ → ℕ}
    {U : Finset V} {d : V → E396Jet I}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Checks.Recovery.present
    (fit : R.terminal.Fit Z T σ η δ U d) (ht : 0 < T) (hz : T ≤ Z^2)
    (x : V) (hx : x ∈ U) :
    (d x).den ≠ 0 ∧ (d x).bound (e396_jet_height (Fintype.card I) R.size) ∧
    H.clip (F.decode (d x)) = 1 ∧ F.val (F.decode (d x)) = (d x).coeff := by
  have hc := fit.paths T dvd_rfl hz ∅ (by simp) x hx
  have hp : 0 < e396_lift_eta σ T * (Fintype.card (E396LiftLabel A J):ℝ)^T := by
    exact mul_pos (Real.exp_pos _) (by positivity)
  have he := hp.trans_le hc
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp he)
  have hu := ((G.mem_freshPaths _).mp hw).2.1
  refine ⟨(fit.legal x hx).1,(fit.legal x hx).2,F.decode_base _,?_⟩
  cases T with
  | zero => omega
  | succ t =>
    rw [List.ofFn_succ,G.permits_cons] at hu
    exact hu.1.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Features.Checks.Recovery.uniform
    [DecidableEq A] [DecidableEq J] [DecidableEq V]
    (h : e396_lift_uniform X Z T D (Fintype.card A) σ η δ)
    (hv : Fintype.card V ≤ X^2) (hg : G.missing ≤ η * Fintype.card V)
    (hc : ∀ t, T ≤ t → t ≤ D → (cost t)^2048 ≤ (Fintype.card A)^t)
    (C : H.Coordinates n k M') (S : C.Sample T (Z^4) cost) (hr : r ≤ Z^2) :
    ∃ (U : Finset V) (d : V → E396Jet I), R.terminal.Fit Z T σ η δ U d := by
  classical
  exact h A J V N (E396LiftKey V N) (E396Jet I) rfl hv G H.law hg cost hc
    S.toPoly.toComparison r hr R.terminal
end
