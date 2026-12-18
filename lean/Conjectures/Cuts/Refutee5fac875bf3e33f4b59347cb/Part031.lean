import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part030

section
open Filter

def SqTrWidth (q : ℕ) := Nat.nthRoot 16 q

variable {α C s : ℝ} {m R q k H d Z Q : ℕ}

lemma SqTrWidth_pow (q : ℕ) : SqTrWidth q ^ 16 ≤ q :=
  Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))

lemma SqTrWidth_lt (hq : 2 ≤ SqTrWidth q) : q+1 ≤ SqTrWidth q ^ 32 := by
  refine (Nat.lt_pow_nthRoot_add_one (n:=16) (by decide) q).trans_le ?_
  rw [show 32 = 2*16 by decide,pow_mul]
  change (SqTrWidth q + 1)^16 ≤ _
  exact Nat.pow_le_pow_left (by nlinarith) _

lemma SqTrWidth_tendsto (hα : 0 < α) :
    Tendsto (fun R : ℕ => SqTrWidth (SqTgQ α (R^1000))) atTop atTop := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have he := (tendsto_rpow_atTop hα).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [he.eventually_ge_atTop (↑(n^16):ℝ)] with R hR
  exact (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).mpr (Nat.le_floor hR)

lemma SqTrQ_pow (α : ℝ) (R : ℕ) : (((R^1000:ℕ):ℝ))^α = (R:ℝ)^(1000*α) := by
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

lemma SqTrQ_le (hα : α ≤ 1/1000) (hR : 1 ≤ R) : SqTgQ α (R^1000) ≤ R := by
  have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR : (1:ℝ) ≤ R)
    (by linarith : 1000*α ≤ 1)
  rw [Real.rpow_one,← SqTrQ_pow] at he
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans he)

lemma SqTrWidth_large (hR : 1 ≤ R) (hq : q = SqTgQ α (R^1000))
    (hf : 2 ≤ SqTrWidth q) (hm : 4000 ≤ 1000*α*m) :
    R^4000 ≤ SqTrWidth q ^ (32*m) := by
  have hu : (((R^1000:ℕ):ℝ))^α ≤ ((q+1:ℕ):ℝ) := by
    rw [hq,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have he := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR : (1:ℝ) ≤ R)
    (by exact_mod_cast hm : ((4000:ℕ):ℝ) ≤ 1000*α*m)
  rw [Real.rpow_natCast, Real.rpow_mul_natCast (Nat.cast_nonneg _), ← SqTrQ_pow] at he
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (SqTrWidth_lt hf) m)
  exact_mod_cast he.trans (pow_le_pow_left₀ (by positivity) hu m)

structure SqTrAntiScale (R q m k H : ℕ) (C : ℝ) : Prop where
  large : 4 ≤ R
  draws : q ≤ R
  rank : 0 < m
  cap : m ≤ SqTrWidth q
  robust : C ≤ SqTrWidth q
  freq : 64*m*Real.log (SqTrWidth q) ≤ (SqTrWidth q:ℝ)
  pay : R^4000 ≤ SqTrWidth q ^ m
  trim : 2*H*m^2*(k+1)*2^k ≤ SqTrWidth q

theorem SqTr_anti_scales (hα : 0 < α) (hα' : α ≤ 1/1000) :
    ∃ m : ℕ, ∀ (k H : ℕ) (C : ℝ), ∀ᶠ R : ℕ in atTop,
      SqTrAntiScale R (SqTgQ α (R^1000)) m k H C := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4000/(1000*α))
  have hn' := (div_lt_iff₀' (by positivity : 0 < 1000*α)).mp hn
  have hn0 : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  let m := 32*n
  have hf := SqTrWidth_tendsto hα
  refine ⟨m,fun k H C => ?_⟩
  filter_upwards [eventually_ge_atTop 4,hf.eventually_ge_atTop m,
    hf.eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop.comp hf).eventually_ge_atTop C,
    hf.eventually (SqTr_freq_eventually m),hf.eventually_ge_atTop (2*H*m^2*(k+1)*2^k)]
    with R hR hm hQ hc he ht
  exact ⟨hR,SqTrQ_le hα' (by omega),by unfold m; positivity,hm,hc,he,
    SqTrWidth_large (by omega) rfl hQ hn'.le,ht⟩

end


section
open Filter

variable {α C s : ℝ} {m R q k H d Z Q n N a : ℕ}

lemma SqTrAntiScale.width (h : SqTrAntiScale R q m k H C) : 0 < SqTrWidth q :=
  h.rank.trans_le h.cap

lemma SqTrAntiScale.upper (h : SqTrAntiScale R q m k H C) : SqTrWidth q ≤ R := by
  have he := Nat.pow_le_pow_right h.width (show 1 ≤ 16 by decide)
  rw [pow_one] at he
  exact he.trans ((SqTrWidth_pow q).trans h.draws)

lemma SqTrAntiScale.delete (h : SqTrAntiScale R q m k H C)
    (hs : q*s^2 = (d:ℝ)) (hd : (d:ℝ) ≤ Z*(q:ℝ)^(1/3:ℝ)) :
    (m:ℝ)^3*s^2*(SqTrWidth q:ℝ)^4 ≤ Z := by
  have hq : (1:ℝ) ≤ q := by
    exact_mod_cast (one_le_pow₀ (n:=16) h.width).trans (SqTrWidth_pow q)
  have he : (SqTrWidth q:ℝ)^8 ≤ Real.sqrt q := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    exact_mod_cast SqTrWidth_pow q
  have hu : (m:ℝ)^3*(SqTrWidth q:ℝ)^4 ≤ Real.sqrt q := by
    refine le_trans ?_ he
    have hh := Nat.pow_le_pow_right h.width (show 3 + 4 ≤ 8 by decide)
    rw [pow_add] at hh
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.cap 3)).trans hh
  have hl : (q:ℝ)^(1/3:ℝ) ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hq)
  calc
    _ = q*s^2*((m:ℝ)^3*(SqTrWidth q:ℝ)^4) := by ring
    _ ≤ Z*Real.sqrt q*Real.sqrt q := by rw [hs]; gcongr; exact hd.trans (by gcongr)
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]

lemma SqTrAntiScale.polar (h : SqTrAntiScale R q m k H C)
    (ha : 0 < a) :
    (H:ℝ)*(m*(((k+1:ℕ):ℝ)*2^k)) ≤
      (R:ℝ)^1000*(SqTrRho R*a*SqTrWindow m (SqTrWidth q)) := by
  have hR : 0 < R := by have := h.large; omega
  have hQ := h.width
  have hm := h.rank
  have he : (2:ℝ)*H*(m:ℝ)^2*↑(k+1:ℕ)*2^k ≤ SqTrWidth q := by exact_mod_cast h.trim
  have hh : (SqTrWidth q:ℝ)^3 ≤ R := by
    exact_mod_cast (Nat.pow_le_pow_right hQ (show 3 ≤ 16 by decide)).trans
      ((SqTrWidth_pow q).trans h.draws)
  have hu := mul_le_mul_of_nonneg_right he (sq_nonneg (SqTrWidth q:ℝ))
  have hl : (R:ℝ) ≤ R*(a:ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast ha)
  rw [SqTrRho,SqTrWindow,pow_succ (R:ℝ) 999]
  field_simp
  linarith only [hu,hh,hl]

lemma SqTrAntiScale.size (h : SqTrAntiScale R q m k H C)
    (ha : 0 < a) (hH : 0 < H) (hn : H*n ≤ R^1000) (hN : 2*R^1000 ≤ H*N) :
    (n:ℝ)*(SqTrRho R*a*SqTrWindow m (SqTrWidth q)) + m*(((k+1:ℕ):ℝ)*2^k) ≤
      N*(SqTrRho R*a*SqTrWindow m (SqTrWidth q)) := by
  have hn' : (H:ℝ)*n ≤ (R:ℝ)^1000 := by exact_mod_cast hn
  have hN' : 2*(R:ℝ)^1000 ≤ (H:ℝ)*N := by exact_mod_cast hN
  have hp : 0 ≤ SqTrRho R*a*SqTrWindow m (SqTrWidth q) := by
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)) (div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
  linarith only [h.polar ha,mul_le_mul_of_nonneg_right hn' hp,mul_le_mul_of_nonneg_right hN' hp]

variable {ι J I D : Type*} [Fintype ι] [Fintype D] [Fintype I] [DecidableEq ι]
    [DecidableEq I] [DecidableEq D] [Nonempty ι] [Nonempty D]
    {rel : J → ι → ℤ} {B : ℕ}

open scoped Classical in
theorem SqTrAntiScale.bound (h : SqTrAntiScale R (Fintype.card D) m k H C)
    (hB : 2 ≤ B) (hrob : SqAnRealRobust rel Z C) (hc : 0 < C)
    (hs : 0 < s) (hscale : Fintype.card D*s^2 = (Fintype.card ι:ℝ))
    (hz : (Fintype.card ι:ℝ) ≤ Z*(Fintype.card D:ℝ)^(1/3:ℝ))
    (hN : Fintype.card I ≤ R^2001) :
    SqPrProb (fun w : I → D → SqMdDraw ι B =>
      ¬ SqTrNoBox rel (SqAnWord ∘ w) (s/B) (SqTrWindow m (SqTrWidth (Fintype.card D)))
        (m*Fintype.card ι) m) ≤ 1/(R:ℝ)^1000 :=
  SqTr_no_box_numeric h.large hB hrob hc h.robust h.rank (h.cap.trans h.upper)
    h.width h.upper h.draws hs hscale h.freq (h.delete hscale hz) hN h.pay le_rfl
    (Nat.mul_pos h.rank Fintype.card_pos)

end





section
open Finset
open scoped Classical

variable {W A J : Type} [Fintype W] [DecidableEq W] [Fintype A]
    {T : SqAnTower} {j P H l m q B d N : ℕ} {p : SqRdSetup} {cap : ℝ}

theorem SqTr_draw_projection (T : SqAnTower) (j : ℕ) (E : (W → Fin q → SqMdDraw A B) → Prop) :
    SqAnProb (fun x : W → T.Sample A q B j => E (fun i => (x i).1.1)) = SqPrProb E := by
  let : Nonempty (SqAnUnused T.K (T.N j)) := ⟨fun i => ⟨0,T.N_pos j i.val⟩⟩
  let E' (w : W → (Fin q → SqMdDraw A B) × SqAnUnused T.K (T.N j)) :=
    E (fun i => (w i).1)
  exact (SqAnProb_fst (Y := Fin (T.K+1)) E').trans
    (SqRd_prob_product (SqAnUnused T.K (T.N j)) E)

noncomputable abbrev SqTrDelta (p : SqRdSetup) (t m : ℕ) :=
  SqTrWindow m (SqTrWidth (SqTgQ p.α t))

abbrev SqTrTowerNoBox (T : SqAnTower) (p : SqRdSetup) (cap : ℝ) (d N m j : ℕ)
    (R : J → A → ℤ) (x : W → T.Draw A p.α j) : Prop :=
  SqTrNoBox R (SqRdWords (fun i => (x i).1.1))
    ((SqRdAt p cap T.t d N).s / SqRdDigits p T.t) (SqTrDelta p T.t m) (m*d) m

variable [Nonempty A] {R : J → A → ℤ}



theorem SqTr_draw_bound (h : SqTrAntiScale P (SqTgQ p.α T.t) m l H p.D)
    (hs : SqRdStageAt p cap T.t d N)
    (ha : Fintype.card A = d) (hw : Fintype.card W = N)
    (hN : N ≤ P^2001) (hr : SqAnRobust R (SqTgErase (SqTgQ p.α T.t) d) p.D)
    (j : ℕ) :
    SqAnProb (fun x : W → T.Draw A p.α j =>
      ¬ SqTrTowerNoBox T p cap d N m j R x) ≤ 1/(P:ℝ)^1000 := by
  let c := SqRdAt p cap T.t d N
  have hc : SqPrSized c := hs.calibration.sized
  have hq : Fintype.card (Fin c.q) = c.q := Fintype.card_fin _
  let : Nonempty (Fin c.q) := ⟨⟨0,by exact_mod_cast hc.q1⟩⟩
  have he : SqTrAntiScale P (Fintype.card (Fin c.q)) m l H p.D := by rw [hq]; exact h
  have hdim := SqTgSized_erase hc
  have hscale := hc.scale
  rw [show c.d = d from rfl] at hdim hscale
  have hex := he.bound (I:=W) (B:=SqRdDigits p T.t) hs.calibration.range (SqAnRobust_real hr)
    (zero_lt_one.trans_le hs.calibration.width) hc.norm
    (by rw [hq,ha]; exact hscale) (by rw [hq,ha]; exact hdim) (hw.le.trans hN)
  rw [ha,hq] at hex
  let E (w : W → Fin c.q → SqMdDraw A (SqRdDigits p T.t)) :=
    ¬ SqTrNoBox R (SqRdWords w) (c.s/SqRdDigits p T.t) (SqTrDelta p T.t m) (m*d) m
  exact (SqTr_draw_projection T j E).le.trans hex

end


section
open Filter

variable {p : SqRdSetup} {T : SqAnTower} {C C' D cap β : ℝ} {H m l P d N t : ℕ}

lemma SqTr_alpha_le (h : SqRdRegime p cap C C') : p.α ≤ 1/1000 := by
  have ha : (1:ℝ) ≤ p.a := by linarith only [h.fixed.amp]
  have hc : (1:ℝ) ≤ (p.a:ℝ)*C := one_le_mul_of_one_le_of_one_le ha h.fixed.dimension
  linarith only [h.fixed.entropy,mul_le_mul_of_nonneg_right hc h.fixed.exponent.le,
    h.fixed.exponent]

lemma SqTr_a_pos (h : SqRdRegime p cap C C') : 0 < p.a := by
  exact Nat.cast_pos.mp (by linarith only [h.fixed.amp] : (0:ℝ) < p.a)

lemma SqTr_sample_count (he : t = P^1000) (hD : D ≤ P) (hN : (N:ℝ) ≤ D*(t:ℝ)^2) :
    N ≤ P^2001 := by
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  refine hN.trans ((mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans ?_)
  rw [he,Nat.cast_pow,Nat.cast_pow,← pow_mul]
  exact (pow_succ' (P:ℝ) 2000).symm.le

lemma SqTr_rank_count (ht : 0 < Real.log t) (hC : H*(m:ℝ)*C ≤ Real.log t)
    (hd : (d:ℝ)*Real.log t ≤ C*t) : H*(m*d) ≤ t := by
  have he := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (H:ℝ)*m))
  have hh := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α:=ℝ) t)
  exact_mod_cast le_of_mul_le_mul_right
    (by linarith only [he,hh] : (H:ℝ)*(m*(d:ℝ))*Real.log t ≤ (t:ℝ)*Real.log t) ht

lemma SqTr_list_count (ht : 2 ≤ H*β) (hm : β*t ≤ (N:ℝ)) : 2*t ≤ H*N := by
  exact_mod_cast (show (2:ℝ)*t ≤ H*(N:ℝ) by
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) H)])

lemma SqTr_draw_small (h : 8 ≤ P) : 1/(P:ℝ)^1000 ≤ 1/8 := by
  have hP : (8:ℝ) ≤ P := by exact_mod_cast h
  have hp := pow_le_pow_right₀ (by linarith only [hP] : (1:ℝ) ≤ P) (by decide : 1 ≤ 1000)
  rw [pow_one] at hp
  exact one_div_le_one_div_of_le (by norm_num) (hP.trans hp)

lemma SqTrAntiScale.delta (h : SqTrAntiScale P (SqTgQ p.α t) m l H p.D) :
    0 < SqTrDelta p t m := by
  have he := h.width
  have hf := h.rank
  exact div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hf))
    (pow_pos (Nat.cast_pos.mpr he) _))

end





section
open Filter Finset
open scoped Classical

structure SqTrTower (p : SqRdSetup) (T : SqAnTower) (cap C C' D β : ℝ) (P m l : ℕ) :
    Prop where
  time : T.t = P^1000
  dim : ∀ {d : ℕ}, (d:ℝ)*Real.log T.t ≤ C*T.t → d ≤ T.t
  delta : 0 < SqTrDelta p T.t m
  size : ∀ {d n : ℕ}, (d:ℝ)*Real.log T.t ≤ C*T.t → β*T.t ≤ (n:ℝ) →
    (((m*d:ℕ):ℝ))*(SqTrRho P*p.a*SqTrDelta p T.t m) + m*(((l+1:ℕ):ℝ)*2^l) ≤
      n*(SqTrRho P*p.a*SqTrDelta p T.t m)
  length : m+(2+p.K) ≤ l+1
  amp : 0 < p.a
  sized : SqTrSized P p.K p.colors l
  bound : ∀ {W A J : Type} [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A] {d N : ℕ}
    {R : J → A → ℤ}, (d:ℝ)*Real.log T.t ≤ C*T.t → (T.t:ℝ) ≤ C'*d*Real.log T.t →
    (N:ℝ) ≤ D*(T.t:ℝ)^2 → Fintype.card A = d → Fintype.card W = N →
    SqAnRobust R (SqTgErase (SqTgQ p.α T.t) d) p.D → ∀ j : ℕ,
    SqAnProb (fun x : W → T.Draw A p.α j => ¬ SqTrTowerNoBox T p cap d N m j R x) ≤ 1/8

variable {p : SqRdSetup} {T : SqAnTower} {C C' D cap β : ℝ} {H m l P : ℕ}

theorem SqTr_tower_of_scale (h : SqRdRegime p cap C C') (he : T.t = P^1000)
    (ht : SqTrSized P p.K p.colors l) (hP : 8 ≤ P) (hD : D ≤ P)
    (hl : m+(2+p.K) ≤ l+1) (hH : 0 < H) (hβ : 2 ≤ H*β)
    (hs : SqTrAntiScale P (SqTgQ p.α T.t) m l H p.D)
    (hC : C ≤ Real.log T.t) (hC' : H*(m:ℝ)*C ≤ Real.log T.t)
    (hstage : ∀ d N : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → (T.t:ℝ) ≤ C'*d*Real.log T.t →
      (N:ℝ) ≤ D*(T.t:ℝ)^2 → SqRdStageAt p cap T.t d N) :
    SqTrTower p T cap C C' D β P m l := by
  have ht' := zero_lt_one.trans_le (h.fixed.dimension.trans hC)
  have ha := SqTr_a_pos h
  refine ⟨he,?_,hs.delta,?_,hl,ha,ht,?_⟩
  · intro d hd
    simpa only [one_mul] using SqTr_rank_count (H:=1) (m:=1) ht' (by simpa using hC) hd
  · intro d n hd hn
    exact hs.size ha hH ((SqTr_rank_count ht' hC' hd).trans_eq he)
      (by rw [← he]; exact SqTr_list_count hβ hn)
  · intro W A J _ _ _ _ d N R hd hd' hN ha' hw hr j
    exact (SqTr_draw_bound hs (hstage d N hd hd' hN) ha' hw (SqTr_sample_count he hD hN)
      hr j).trans (SqTr_draw_small hP)



theorem SqTr_tower (h : SqRdRegime p cap C C') (hc : 0 < C') (D : ℝ) (hβ : 0 < β) :
    ∃ m l : ℕ, ∀ᶠ P : ℕ in atTop, ∀ T : SqAnTower, T.t = P^1000 →
      SqTrTower p T cap C C' D β P m l := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/β)
  have hH' : 0 < H := Nat.cast_pos.mp (lt_trans (by positivity) hH)
  obtain ⟨m,hm⟩ := SqTr_anti_scales h.fixed.exponent (SqTr_alpha_le h)
  let l := m+(2+p.K)
  have ht : Tendsto (fun P : ℕ => P^1000) atTop atTop := tendsto_pow_atTop (by decide)
  have hr := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp (hr.comp ht)
  refine ⟨m,l,?_⟩
  filter_upwards [eventually_ge_atTop 8,hr.eventually_ge_atTop D,
    SqTr_sized p.K p.colors l,hm l H p.D,hlog.eventually_ge_atTop C,
    hlog.eventually_ge_atTop (H*(m:ℝ)*C),ht.eventually (SqRd_envelope hc C D),
    ht.eventually (h.events (loss:=1/4) (by norm_num) le_rfl 0)]
    with P hP hD hs hp hl hu henv hevent
  intro T he
  refine SqTr_tower_of_scale h he hs hP hD (Nat.le_succ _) hH'
    ((div_lt_iff₀ hβ).mp hH).le (by rw [he]; exact hp)
    (by rw [he]; exact hl) (by rw [he]; exact hu) ?_
  rw [he]
  intro d N hd hd' hN
  exact (hevent d N (henv d N hd hd' hN) hd').stage

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l D F m : ℕ} {Y : SqTwLayer b k}
    {S₀ I U S : Finset W} {H H' M : ℝ} {a : SqPrSizes}

structure sqMPlan (T : SqAnTower) (p : SqRdSetup) (G R D F C m l : ℕ) (H H' M : ℝ) :
    Prop where
  root : T.Root p.α R
  step : 0 < G
  supply : ∀ i < T.J, SqTwRough T.cut (sqMLayerMod T G i)
  primes : SqCgPrimeCover G p.α D (R^1000)
  large : 8*(15^1100) < R
  minimum : 40000 ≤ R
  gap : 1000 ≤ T.F
  exponent : 0 < p.α
  upper : p.α ≤ 1
  factor : 1 ≤ F
  cost : 10^10*(D:ℝ)*10000 ≤ (F:ℝ)^2
  room : (F:ℝ)*(↑(2*p.a:ℕ):ℝ)^2 ≤ R
  deletion : SqAnFixedDeletion p.α C ≤ p.D
  vc : SqAmCalibration p H F
  amplify : SqAmScale T p.α H (2*p.a) C
  tests : SqMdDecisionScale p.α D 10000 2 R (2*p.a) C
  budget : sqMSampleBudget T.J T.F R (2*p.a) H D
  sampling : T.Laws p M H H' (1/200) (1/4) D 10000 C
  transfer : SqTrTower p T M H H' D (1/(4*(↑(2*p.a:ℕ):ℝ))) R m l

variable (z : sqMPlan T p G R D F C m l H H' M)
include z

lemma sqMPlan.code (hj : j < T.J) :
    sqMCodeScale T (sqMLayerMod T G j) (T.t^100) R j :=
  ⟨(by decide : 2 ≤ 40000).trans z.minimum,
    z.root.time,z.gap,le_rfl,hj,z.sampling.test.order,z.supply j hj⟩

lemma sqMPlan.width : F ≤ T.t := by
  have ha : (1:ℝ) ≤ (↑(2*p.a:ℕ):ℝ) := by exact_mod_cast SqAm_height_pos z.vc
  have hf : (F:ℝ) ≤ R :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ha)).trans z.room
  exact (Nat.cast_le.mp hf).trans (SqCgTime z.root.time)

lemma sqMPlan.size {J : Type} [Fintype J] {γ : ℝ}
    (hd : R^990 ≤ Fintype.card J)
    (hr : SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^C) γ) :
    sqMCodeSize J R (SqMdQ p.α T.t) (SqMdB p.α T.t) := by
  rw [z.root.time] at hr ⊢
  exact ⟨z.large,z.minimum,hd,z.tests.slots,z.tests.digit,hr.digits⟩

lemma sqMPlan.count (hw : Fintype.card W = D*T.t^2) :
    (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2 := by rw [hw,Nat.cast_mul,Nat.cast_pow]

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l D F m : ℕ} {Y : SqTwLayer b k}
    {S₀ I U S : Finset W} {H H' M : ℝ} {a : SqPrSizes}

variable {B : ℕ} [Nonempty (SqTwAlphabet b k)]
    {X : W → T.Sample (SqTwAlphabet b k) d B j}

theorem sqMPlan.test (z : sqMPlan T p G R D F C m l H H' M)
    (hj : j < T.J) (hm : SqTwLocal Y.mat (sqMLayerMod T G j) (T.t^C) Y.val)
    (hsmall : sqMCodeSize (SqTwAlphabet b k) R d B)
    (hready : sqMCodeReady T hm.kills j (T.t^100) R d)
    (hd : d = SqMdQ p.α (R^1000)) (hB : B = SqMdB p.α (R^1000))
    (hreg : sqMRegularLayer T j R (sqMCount T.t (2*p.a)) X)
    (htest : T.Test j (sqMLayerMod T G j) C (T.t^10000) p.α D 10000 4 F Y.val
      (SqCgBasis (SqTwAlphabet b k)) X)
    (hw : Fintype.card W = D*T.t^2)
    (hsize : (S₀.card:ℝ) = T.t ∨ (S₀.card:ℝ) = F*(T.t:ℝ))
    (hsel : SqAmSelection T G j (2*p.a) C Y.val (SqCgBasis (SqTwAlphabet b k)) X S₀ I)
    (hinj : Function.Injective (sqMPhysical T G j Y.val ∘ X))
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G j Y.val ∘ X)))
    (hscale : |a.s/(B:ℝ)| ≤ (R:ℝ)^500)
    (htw : SqRdTowerList p a T G j u (1/200) Y.val X I U S (SqTwR Y.mat))
    (hi : SqRdInstalled p a T G j u R (2*p.a) l Y X U S) :
    (S₀.card:ℝ) < (F:ℝ)*T.t ∧
    ∀ x, sqMDeeper T G j d B Y.val x →
      ¬ SqAmAdmissible (insert x (S₀.image (sqMPhysical T G j Y.val ∘ X))) := by
  subst d B
  have hf : 1 ≤ (F:ℝ) := by exact_mod_cast z.factor
  have hh := SqAm_root_list z.root z.tests z.exponent z.upper (by norm_num)
    hf z.cost (z.count hw) htest hsize (SqAm_height_pos z.vc) hsel htw.sub le_rfl htw.mass
  exact sqMInstalled z.root z.step (z.code hj) hm z.sampling.cap hsmall hready
    z.budget hreg hh z.room le_rfl z.transfer.sized z.primes hscale hsel.covers
    hinj.injOn hadm htw hi

lemma sqMPlan.fraction (z : sqMPlan T p G R D F C m l H H' M)
    (hsize : (S₀.card:ℝ) = T.t ∨ (S₀.card:ℝ) = F*(T.t:ℝ))
    (hsel : SqAmSelection T G j (2*p.a) C Y.val (SqCgBasis (SqTwAlphabet b k)) X S₀ I)
    (htw : SqRdTowerList p a T G j u (1/200) Y.val X I U S (SqTwR Y.mat)) :
    1/(4*(↑(2*p.a:ℕ):ℝ))*T.t ≤ (S.card:ℝ) := by
  have ha := SqAm_height_pos z.vc
  have hf : 1 ≤ (F:ℝ) := by exact_mod_cast z.factor
  have hn : (T.t:ℝ) ≤ S₀.card :=
    hsize.elim (fun h => h.ge) (fun h => (le_mul_of_one_le_left (Nat.cast_nonneg _) hf).trans h.ge)
  have he := SqAm_retained hsel le_rfl htw.mass
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [hn,he,Nat.cast_nonneg (α:=ℝ) T.t]

end





section
open Filter

noncomputable def SqTwWidth (t : ℕ) := ⌈(t:ℝ)/Real.log (t:ℝ)⌉₊

noncomputable def SqTwCount (C : ℕ → ℕ) (t i : ℕ) := C i * SqTwWidth t

def SqTwRankBase (J N A i : ℕ) := N * (3+2*A)^(J-i)

section
variable {J n t D N A : ℕ} {α : ℝ} {B K : ℕ → ℕ}

theorem SqTwWidth_log (ht : 1 < t) :
    (t:ℝ) ≤ SqTwWidth t * Real.log (t:ℝ) ∧
      SqTwWidth t * Real.log (t:ℝ) ≤ 2*(t:ℝ) := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have h := Real.log_pos ht'
  refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _), ?_⟩
  have ha := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (t:ℝ)/Real.log (t:ℝ))) h
  rw [add_mul,div_mul_cancel₀ _ h.ne'] at ha
  unfold SqTwWidth
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ))]

theorem SqTwCount_log (ht : 1 < t) (B : ℕ → ℕ) (i : ℕ) :
    (B i:ℝ)*t ≤ SqTwCount B t i * Real.log (t:ℝ) ∧
      SqTwCount B t i * Real.log (t:ℝ) ≤ 2*(B i:ℝ)*t := by
  rw [SqTwCount, Nat.cast_mul,mul_assoc, mul_assoc]
  have h := SqTwWidth_log ht
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
    (mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ) ≤ B i)).trans_eq (by ring)⟩

theorem SqTwPrimes_width (ha : α ≤ 1) (ht : 1 < t) (D : ℕ) :
    Fintype.card ↥(SqTwPrimes α D t) ≤ 6*D*SqTwWidth t := by
  rw [Fintype.card_coe]
  have hl := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  have hc := (SqTwPrimes_card ha ht.le D).trans
    (mul_le_mul_of_nonneg_left (SqTwWidth_log ht).1 (by positivity))
  rw [← mul_assoc] at hc
  exact_mod_cast le_of_mul_le_mul_right hc hl

theorem SqTwRanks_scaled (h : SqTwRanks J N B K) {M : ℕ} (hm : M ≤ N*SqTwWidth t) :
    SqTwRanks J M (SqTwCount B t) (SqTwCount K t) := by
  refine ⟨fun i hi => hm.trans (Nat.mul_le_mul_right _ (h.last i hi)), ?_⟩
  intro i hi
  refine (Nat.add_le_add_left hm _).trans ?_
  have hs := Nat.mul_le_mul_right (SqTwWidth t) (h.next i hi)
  simpa only [add_mul, mul_assoc, SqTwCount] using hs

theorem SqTwRanks_primes (h : SqTwRanks J ((n+1)*(6*D)) B K) (ha : α ≤ 1) (ht : 1 < t) :
    SqTwRanks J ((n+1)*Fintype.card ↥(SqTwPrimes α D t)) (SqTwCount B t) (SqTwCount K t) :=
  SqTwRanks_scaled h (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (SqTwPrimes_width ha ht D))

theorem SqTwRankBase_min (J N A i : ℕ) : N ≤ SqTwRankBase J N A i := by
  exact Nat.le_mul_of_pos_right N (pow_pos (by omega) _)

theorem SqTwRankBase_next {i : ℕ} (hi : i < J) (N A : ℕ) :
    SqTwRankBase J N A i = SqTwRankBase J N A (i+1) * (3+2*A) := by
  rw [SqTwRankBase, SqTwRankBase, show J-i = J-(i+1)+1 by omega, pow_succ, mul_assoc]



theorem SqTwRanks_geometric (h : (n+1)*(6*D) ≤ N) (J A : ℕ) :
    SqTwRanks J ((n+1)*(6*D)) (SqTwRankBase J N A) (fun i => A * SqTwRankBase J N A i) := by
  refine ⟨fun i _ => h.trans (SqTwRankBase_min J N A i), ?_⟩
  intro i hi
  rw [SqTwRankBase_next (by omega : i < J)]
  have he := h.trans (SqTwRankBase_min J N A (i+1))
  exact le_trans (Nat.add_le_add_left he _) (le_of_eq (by ring))

theorem SqTwWidth_eventually {a : ℝ} (ha : a < 1) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, C * (t:ℝ)^a ≤ SqTwWidth t := by
  filter_upwards [SqMdPower_compare ha C 1,eventually_gt_atTop (1:ℕ)] with t h ht
  rw [pow_one, Real.rpow_one, mul_right_comm] at h
  exact le_of_mul_le_mul_right (h.trans (SqTwWidth_log ht).1)
    (Real.log_pos (by exact_mod_cast ht))

theorem SqTwWidth_pos (ht : 1 < t) : 0 < SqTwWidth t := by
  have hl := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  exact Nat.ceil_pos.mpr (by positivity)

theorem SqTwWidth_le (ht : 1 ≤ Real.log (t:ℝ)) : SqTwWidth t ≤ t := by
  apply Nat.ceil_le.mpr
  exact div_le_self (by positivity) ht


theorem SqTwCount_eventually (hb : ∀ i < J, 0 < B i) {a : ℝ} (ha : a < 1) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ i < J, 0 < SqTwCount B t i ∧
      C*(t:ℝ)^a ≤ SqTwCount B t i ∧ SqTwCount B t i ≤ t^2 := by
  apply SqTwEventually_lt
  intro i hi
  filter_upwards [SqTwWidth_eventually ha C, SqMdLog_eventually 1, eventually_gt_atTop (1:ℕ),
    eventually_ge_atTop (B i)] with t hl hh ht hB
  refine ⟨Nat.mul_pos (hb i hi) (SqTwWidth_pos ht),hl.trans ?_,?_⟩
  · exact_mod_cast Nat.le_mul_of_pos_left (SqTwWidth t) (hb i hi)
  rw [pow_two]
  exact Nat.mul_le_mul hB (SqTwWidth_le hh)

end
end





section
open Matrix

section
variable {B I K : Type*}


def SqTwRowEquiv (B I K : Type*) : (I ⊕ K) ⊕ (B ⊕ K) ≃ SqTwSlots B I K where
  toFun := Sum.elim SqTwE SqTwB
  invFun
    | .inl (.inl (.inl b)) => .inr (.inl b)
    | .inl (.inl (.inr i)) => .inl (.inl i)
    | .inl (.inr k) => .inr (.inr k)
    | .inr k => .inl (.inr k)
  left_inv := by rintro ((i|k)|(b|k)) <;> rfl
  right_inv := by rintro (((b|i)|k)|k) <;> rfl

theorem SqTwPartition (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    A.submatrix (SqTwRowEquiv B I K) id = (SqTwR A).fromRows (SqTwShort A) := by
  ext i j
  cases i <;> rfl

theorem SqTwFull_test {G : Type*} [Fintype B] [Fintype I] [Fintype K] [AddCommGroup G]
    (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) (x : SqTwSlots B I K → G) :
    (∀ i, SqAnDot (A i) x = 0) ↔
      (∀ i, SqAnDot (SqTwR A i) x = 0) ∧ (∀ i, SqAnDot (SqTwShort A i) x = 0) :=
  ⟨fun h => ⟨fun i => h (SqTwE i), fun i => h (SqTwB i)⟩,
    fun h => SqTwSplit A (fun v => SqAnDot v x = 0) h.1 h.2⟩

end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {J L : ℕ}
    {b k : ℕ → ℕ} {H : ℝ} {Z F U : ℕ → ℝ} {P : SqTwExtra b k} {X : SqTwLayers b k}

theorem SqTwLinks (h : SqTwTower p J L H Z F U P X) :
    sqMLinks (SqTwProduct p) (fun j : Fin J => (X j.val).val) := by
  intro j l hjl
  obtain ⟨e,he⟩ := SqTwTower_nested h (Fin.le_iff_val_le_val.mp hjl.le) l.isLt
  exact ⟨e,he.code⟩

theorem SqTwFull (h : SqTwTower p J L H Z F U P X) (j : Fin J) :
    SqTwLocal (X j.val).mat (SqTwProduct p ^ (J-j.val)) L (X j.val).val :=
  (h j.val j.isLt).good.full

theorem SqTwFull_layer {T : SqAnTower} (h : SqTwTower p T.J L H Z F U P X) (j : Fin T.J) :
    SqTwLocal (X j.val).mat (sqMLayerMod T (SqTwProduct p) j.val) L (X j.val).val :=
  SqTwFull h j

theorem SqTwFull_projection (h : SqTwTower p J L H Z F U P X) (j : Fin J) :
    let a := (X j.val).mat
    let f := SqTwProjection (SqTwFull h j).kills
    Finite (SqTwQuot a) ∧ Nat.card (SqTwQuot a) = a.det.natAbs ∧
      Function.Surjective f ∧ SqTwRough L (Nat.card f.ker) := by
  have ha := SqTwFull h j
  exact ⟨SqTwQuot_finite _ ha.det_ne,SqTwQuot_card _ ha.det_ne,
    SqTwProjection_surjective ha.kills ha.pos ha.primitive,SqTwLocal_kernel ha⟩

theorem SqTwFull_operator (h : SqTwTower p J L H Z F U P X) (j : Fin J) :
    SqAnOperator (SqTwR (X j.val).mat) H ∧ SqAnOperator (SqTwShort (X j.val).mat) (U j.val) := by
  have a := (h j.val j.isLt).good
  refine ⟨?_, SqTwShort_upper a.bound⟩
  apply SqTwR_operator _ _ _ _ _ a.pair.base.stable.upper
  rw [SqTwFromCols]
  exact a.pair.mix.stable.upper

theorem SqTwLayer_robust {d r N : ℕ} {D : ℝ} {Y : SqTwLayer d r}
    (hb : SqAnRobust Y.R N D) (hm : SqAnRobust Y.S N D) :
    SqAnRobust (SqTwR Y.mat) N D := by
  apply SqTwR_robust _ _ _ _ _ hb
  rw [SqTwFromCols]
  exact hm

end
end






section
open Filter Matrix

structure SqTwReady (J n D t : ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  large : 1 < t
  top : 2^(n+1)*D ≤ t
  small : α ≤ 1
  exponents : SqTwExponents J n μ α
  budget : SqTwBudget J n (SqTwY n t) (SqTwH α t) (SqTwZ μ t) (SqTwF μ t) (SqTwU μ t)
  base : ∀ i < J, 2 * SqTwZ μ t i ≤ (t:ℝ)^(μ i / 5) ∧ SqTwH α t ≤ SqTwZ μ t i


def SqTwChoices (J D t L : ℕ) (μ : ℕ → ℝ) (α : ℝ) {b k : ℕ → ℕ} (P : SqTwExtra b k) :=
  ∀ i < J, SqTwSupply (b i) (k i) (SqTwG α D t ^ (J-i)) L
    (SqTwZ μ t i) (SqTwH α t) (SqTwF μ t i) (P i)

abbrev SqTwRealized (J D t L : ℕ) (μ : ℕ → ℝ) (α : ℝ) {b k : ℕ → ℕ}
    (P : SqTwExtra b k) (X : SqTwLayers b k) :=
  SqTwTower (SqTwP α D t) J L (SqTwH α t) (SqTwZ μ t) (SqTwF μ t) (SqTwU μ t) P X

section
variable {J n D t L R : ℕ} {μ : ℕ → ℝ} {α : ℝ}
  {b k : ℕ → ℕ} {P : SqTwExtra b k} {X : SqTwLayers b k}

theorem SqTwReady_eventually (h : SqTwExponents J n μ α) (ha : α ≤ 1) (D : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqTwReady J n D t μ α := by
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_ge_atTop (2^(n+1)*D),
    SqTwBudget_eventually h] with t ht hd hb
  exact ⟨ht,hd,ha,h,hb.1,hb.2⟩

theorem SqTwReady_power (h : SqTwExponents J n μ α) (ha : α ≤ 1) (D : ℕ) :
    ∀ᶠ R : ℕ in atTop, SqTwReady J n D (R^1000) μ α :=
  (tendsto_pow_atTop (by decide : (1000:ℕ) ≠ 0)).eventually (SqTwReady_eventually h ha D)

theorem SqTwReady_cut (a : SqTwReady J n D t μ α) {K : ℕ} (hk : 2 ≤ K) :
    D*t ≤ t^K := by
  have hd : D ≤ t := (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2:ℕ)) (n+1))).trans a.top
  exact le_trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hd : D*t ≤ t^2)
    (Nat.pow_le_pow_right (by have := a.large; omega) hk)


theorem SqTwConstruct (a : SqTwReady J n D t μ α) (hl : D*t ≤ L)
    (hr : SqTwRanks J ((n+1)*Fintype.card ↥(SqTwPrimes α D t)) b k)
    (hs : SqTwChoices J D t L μ α P) :
    ∃ X : SqTwLayers b k, SqTwRealized J D t L μ α P X := by
  obtain ⟨_,hy⟩ := SqTwPrimes_radices (α := α) a.large.le a.top hl
  exact SqTwBuild hy hr a.budget hs


theorem SqTwConstruct_counts (a : SqTwReady J n D t μ α) (hl : D*t ≤ L)
    (hr : SqTwRanks J ((n+1)*(6*D)) b k)
    {Q : SqTwExtra (SqTwCount b t) (SqTwCount k t)}
    (hs : SqTwChoices J D t L μ α Q) :
    ∃ X, SqTwRealized J D t L μ α Q X :=
  SqTwConstruct a hl (SqTwRanks_primes hr a.small a.large) hs

theorem SqTwRealized_base (a : SqTwReady J n D t μ α) (h : SqTwRealized J D t L μ α P X)
    {i : ℕ} (hi : i < J) :
    SqTwBound (SqTwAdjoin (X i).T (SqMdLeft (X i).R) (SqMdRight (X i).R))
      ((t:ℝ)^(μ i / 5)) ((t:ℝ)^(μ i / 5)) :=
  SqTwBase_small (h i hi).good (a.base i hi).1 (a.base i hi).2

theorem SqTwRealized_full (a : SqTwReady J n D (R^1000) μ α)
    (h : SqTwRealized J D (R^1000) L μ α P X) {i : ℕ} (hi : i < J) :
    SqTwBound (X i).mat ((R:ℝ)^4) ((R:ℝ)^4) := by
  have hr : 1 ≤ R := by
    by_contra! hr
    have he : R = 0 := by omega
    have ha := a.large
    simp [he] at ha
  exact SqTwAll_small (h i hi).good a.exponents hi hr

theorem SqTwRealized_links (h : SqTwRealized J D t L μ α P X) :
    sqMLinks (SqTwG α D t) (fun j : Fin J => (X j.val).val) := SqTwLinks h

theorem SqTwRealized_local {T : SqAnTower} (h : SqTwRealized T.J D t L μ α P X)
    (j : Fin T.J) :
    SqTwLocal (X j.val).mat (sqMLayerMod T (SqTwG α D t) j.val) L (X j.val).val :=
  SqTwFull_layer h j

end
end




section
open Finset
open scoped Classical BigOperators

variable {I Ω : Type} [Fintype Ω] {X : I → Ω → ℝ} {a : I → ℝ}
    {L : ℕ} {ε : ℝ}

noncomputable def sqMSift (X : I → Ω → ℝ) (S D : Finset I) :=
  𝔼 w, (∏ i ∈ D, X i w) * ∏ i ∈ S, (1-X i w)

noncomputable def sqMRef (a : I → ℝ) (S D : Finset I) :=
  (∏ i ∈ D, a i) * ∏ i ∈ S, (1-a i)

lemma sqMSiftInsert {p : I} {S D : Finset I} (hp : p ∉ S) (hd : p ∉ D) :
    sqMSift X (insert p S) D = sqMSift X S D - sqMSift X S (insert p D) := by
  unfold sqMSift
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun w _ => by rw [prod_insert hp,prod_insert hd]; ring

lemma sqMRefInsert {p : I} {S D : Finset I} (hp : p ∉ S) (hd : p ∉ D) :
    sqMRef a (insert p S) D = sqMRef a S D - sqMRef a S (insert p D) := by
  unfold sqMRef
  rw [prod_insert hp,prod_insert hd]
  ring

lemma sqMSiftLow {S D : Finset I} (hx : ∀ i w, X i w ∈ Set.Icc (0:ℝ) 1) :
    sqMSift X S D ∈ Set.Icc (0:ℝ) (𝔼 w, ∏ i ∈ D, X i w) := by
  have h (w : Ω) : 0 ≤ ∏ i ∈ D, X i w := prod_nonneg (fun i _ => (hx i w).1)
  have he (w : Ω) (i : I) : 0 ≤ 1-X i w := sub_nonneg.mpr (hx i w).2
  exact ⟨expect_nonneg fun w _ => mul_nonneg (h w) (prod_nonneg fun i _ => he w i),
    expect_le_expect fun w _ => mul_le_of_le_one_right (h w) (prod_le_one₀
      (fun i _ => he w i) (fun i _ => sub_le_self _ (hx i w).1))⟩

lemma sqMRefLow {S D : Finset I} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    sqMRef a S D ∈ Set.Icc (0:ℝ) (∏ i ∈ D, a i) := by
  have h : 0 ≤ ∏ i ∈ D, a i := prod_nonneg fun i _ => (ha i).1
  have he (i : I) : 0 ≤ 1-a i := sub_nonneg.mpr (ha i).2
  exact ⟨mul_nonneg h (prod_nonneg fun i _ => he i),
    mul_le_of_le_one_right h (prod_le_one₀ (fun i _ => he i)
      (fun i _ => sub_le_self _ (ha i).1))⟩

lemma sqMSieveBinomial (n r : ℕ) :
    ((n:ℝ)+1)^(r+1) + ((n:ℝ)+1)^r ≤ (n+1+1:ℝ)^(r+1) := by
  rw [pow_succ,
    show ((n:ℝ)+1)^r*((n:ℝ)+1) + ((n:ℝ)+1)^r = ((n:ℝ)+1)^r*(n+1+1) by ring,pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num)) _) (by positivity)

end


section
open Finset
open scoped Classical BigOperators

variable {I Ω : Type} [Fintype Ω] {X : I → Ω → ℝ} {a : I → ℝ}
    {L : ℕ} {ε : ℝ} {U : Finset I}

def sqMSieveInput (X : I → Ω → ℝ) (a : I → ℝ) (U : Finset I) (L : ℕ) (ε : ℝ) : Prop :=
  ∀ D ⊆ U, D.card ≤ L → |(𝔼 w, ∏ i ∈ D, X i w) - ∏ i ∈ D, a i| ≤ ε

lemma sqMSieveLow (hx : ∀ i w, X i w ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (h : sqMSieveInput X a U L ε) {S D : Finset I} (hd : D ⊆ U) (hl : D.card ≤ L) :
    |sqMSift X S D - sqMRef a S D| ≤ ε + (∏ i ∈ D, a i) * ∏ i ∈ S, (1+2*a i) := by
  have hh := sqMSiftLow (S:=S) (D:=D) hx
  have hh' := sqMRefLow (S:=S) (D:=D) ha
  have ht := le_trans (le_abs_self _) (h D hd hl)
  have hc : (∏ i ∈ D, a i) ≤ (∏ i ∈ D, a i) * ∏ i ∈ S, (1+2*a i) := by
    refine le_mul_of_one_le_right (prod_nonneg fun i _ => (ha i).1) (one_le_prod₀ ?_)
    exact fun i _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (ha i).1)
  exact abs_le.mpr ⟨by linarith only [hh.1,hh'.2,he,hc],by linarith only [hh.2,hh'.1,ht,hc]⟩

lemma sqMSieveBound (hx : ∀ i w, X i w ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (h : sqMSieveInput X a U L ε) {S D : Finset I} {r : ℕ}
    (hs : S ⊆ U) (hd : D ⊆ U) (hj : Disjoint S D) (hl : D.card + r ≤ L) :
    |sqMSift X S D - sqMRef a S D| ≤
      ε * (S.card+1:ℝ)^r + (1/2:ℝ)^r * (∏ i ∈ D, a i) * ∏ i ∈ S, (1+2*a i) := by
  induction S using Finset.induction_on generalizing D r with
  | empty =>
    simp only [sqMSift,sqMRef,prod_empty,mul_one,card_empty,Nat.cast_zero,zero_add,one_pow]
    exact (h D hd (by omega)).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (prod_nonneg fun i _ => (ha i).1)))
  | @insert p S hp ih =>
    cases r with
    | zero =>
      rw [pow_zero,mul_one,pow_zero,one_mul]
      exact sqMSieveLow hx ha he h hd (by omega)
    | succ r =>
      obtain ⟨hu,hs'⟩ := insert_subset_iff.mp hs
      obtain ⟨hn,hj'⟩ := disjoint_insert_left.mp hj
      have h1 := ih hs' hd hj' hl
      have h2 := ih (r:=r) hs' (insert_subset hu hd)
        (disjoint_insert_right.mpr ⟨hp,hj'⟩) (by rw [card_insert_of_notMem hn]; omega)
      rw [sqMSiftInsert hp hn, sqMRefInsert hp hn, sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,prod_insert hp,prod_insert hn]
      have h3 := mul_le_mul_of_nonneg_left (sqMSieveBinomial S.card r) he
      simp only [pow_succ] at h3 ⊢
      linarith only [h3]

lemma sqMSieveProduct (hx : ∀ i w, X i w ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (h : sqMSieveInput X a U L ε) :
    (∏ i ∈ U, (1-a i)) - (ε * (U.card+1:ℝ)^L + (1/2:ℝ)^L * ∏ i ∈ U, (1+2*a i)) ≤
      𝔼 w, ∏ i ∈ U, (1-X i w) := by
  have hh := (abs_le.mp (sqMSieveBound hx ha he h (S:=U) (D:=∅) (r:=L) (Subset.refl _)
    (empty_subset _) (disjoint_empty_right _) (by simp))).1
  simp only [sqMSift,sqMRef,prod_empty,one_mul,mul_one] at hh
  linarith only [hh]

end



section
open Finset
open scoped Classical BigOperators

lemma sqMEuler (n : ℕ) (hn : 0 < n) :
    (∏ i ∈ Icc 2 n, (1 - 1/(i:ℝ))) = 1/n ∧
    (∏ i ∈ Icc 2 n, (1 + 2*(1/(i:ℝ)))) ≤ (n:ℝ)^2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have hh : n+1 ∉ Icc 2 n := by simp
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [he,prod_insert hh,prod_insert hh,ih.1,Nat.cast_succ]
    constructor
    · field_simp
      <;> ring
    · refine (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans ?_
      field_simp
      nlinarith [sq_nonneg (n:ℝ)]

lemma sqMEulerPrime (n : ℕ) (hn : 0 < n) :
    1/(n:ℝ) ≤ (∏ i ∈ n.primesLE, (1-1/(i:ℝ))) ∧
    (∏ i ∈ n.primesLE, (1+2*(1/(i:ℝ)))) ≤ (n:ℝ)^2 := by
  have hs : n.primesLE ⊆ Icc 2 n := by
    intro p hp
    obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hh.two_le,hl⟩
  obtain ⟨he,h⟩ := sqMEuler n hn
  rw [←he]
  refine ⟨prod_le_prod_of_subset_of_le_one₀ hs ?_ (fun _ _ _ => sub_le_self _ (by positivity)),
    le_trans (prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))) h⟩
  intro i hi
  exact sub_nonneg.mpr (div_le_self (by norm_num)
    (by exact_mod_cast ((show 1 ≤ 2 by decide).trans (mem_Icc.mp hi).1)))

lemma sqMEulerWeight (i : ℕ) : 1/(i:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by positivity,?_⟩
  by_cases h : i=0
  · simp [h]
  exact div_le_self (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h)

end


section
open Finset
open scoped Classical BigOperators

variable {Ω : Type} [Fintype Ω] {L n : ℕ} {ε : ℝ} {Y : Ω → ℕ}

lemma sqMSieveInd (s : Finset ℕ) (p : ℕ → Prop) :
    (∏ i ∈ s, SqAnInd (p i)) = SqAnInd (∀ i ∈ s, p i) := by
  by_cases hp : ∀ i ∈ s, p i
  · rw [SqAnInd_true hp]
    exact prod_eq_one fun i hi => SqAnInd_true (hp i hi)
  rw [SqAnInd_false hp]
  push Not at hp
  obtain ⟨i,hi,h⟩ := hp
  exact prod_eq_zero hi (SqAnInd_false h)

lemma sqMSieveMoments (hn : 0 < n)
    (h : ∀ b : ℕ, 0 < b → b ≤ n^L →
      |SqAnProb (fun w => b ∣ Y w) - 1/(b:ℝ)| ≤ ε) :
    sqMSieveInput (fun i w => SqAnInd (i ∣ Y w)) (fun i => 1/(i:ℝ)) n.primesLE L ε := by
  intro D hd hl
  have hp (i : ℕ) (hi : i ∈ D) := (Nat.mem_primesLE.mp (hd hi)).2
  have hb : ∏ i ∈ D, i ≤ n^L := by
    refine le_trans ?_ (Nat.pow_le_pow_right hn hl)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (Nat.mem_primesLE.mp (hd hi)).1
  have he (w : Ω) : (∏ i ∈ D, SqAnInd (i ∣ Y w)) = SqAnInd ((∏ i ∈ D, i) ∣ Y w) := by
    rw [sqMSieveInd]
    apply congrArg SqAnInd
    exact propext ⟨prod_primes_dvd _ (fun i hi => (hp i hi).prime),
      fun hl i hi => dvd_trans (dvd_prod_of_mem id hi) hl⟩
  simp_rw [he]
  rw [prod_div_distrib,prod_const_one,← Nat.cast_prod]
  exact h _ (prod_pos fun i hi => (hp i hi).pos) hb

lemma sqMSievePrimes (hn : 0 < n) (he : 0 ≤ ε)
    (h : ∀ b : ℕ, 0 < b → b ≤ n^L →
      |SqAnProb (fun w => b ∣ Y w) - 1/(b:ℝ)| ≤ ε)
    (hcost : ε * ((n:ℝ)+1)^L + (1/2:ℝ)^L * (n:ℝ)^2 ≤ 1/(2*n)) :
    1/(2*(n:ℝ)) ≤ SqAnProb (fun w => SqTwRough n (Y w)) := by
  have hh := sqMSieveProduct (fun i w => ⟨SqAnInd_nonneg _, SqAnInd_le _⟩)
    sqMEulerWeight he (sqMSieveMoments hn h)
  have hc : n.primesLE.card ≤ n := by
    have hs : n.primesLE ⊆ Icc 1 n := fun i hi =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hi).2.pos,(Nat.mem_primesLE.mp hi).1⟩
    simpa [Nat.card_Icc] using card_le_card hs
  obtain ⟨hl,hu⟩ := sqMEulerPrime n hn
  have hh' : ε * (n.primesLE.card+1:ℝ)^L +
      (1/2:ℝ)^L * (∏ i ∈ n.primesLE, (1+2*(1/(i:ℝ)))) ≤ 1/(2*n) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left ?_ he)
      (mul_le_mul_of_nonneg_left hu (by positivity))).trans hcost
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hc 1) _
  refine le_trans (le_trans ?_ hh) ?_
  · rw [show (1:ℝ)/(2*n) = 1/n-1/(2*n) by ring]
    exact sub_le_sub hl hh'
  · refine expect_le_expect fun w _ => ?_
    simp only [← SqAnInd_neg,sqMSieveInd]
    exact SqAnInd_mono fun h =>
      SqTwRough_of_primes fun p hp hn => h p (Nat.mem_primesLE.mpr ⟨hn,hp⟩)

end



section
open Finset Matrix
open scoped Classical BigOperators

variable {J I Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] {C b : ℕ} {x : ℝ}
    {A : J → I → ℤ}

def sqMOrbitGood (A : J → I → ℤ) (C : ℕ) (x : ℝ) : Prop :=
  ¬ SqMdFails (I:=I) (A:=I) (fun _ _ => id) C x A

lemma sqMOrbitGoodProb [Nonempty Ω] [DecidableEq I] [DecidableEq J]
    {k e r L : ℕ} {δ τ y : ℝ} {ξ : Ω → ℤ}
    (hp : SqMdRates C k e r L δ τ x y)
    (hs : SqMdSparse ξ δ) (hj : Fintype.card I ≤ Fintype.card J + 1)
    (X : J → I → ℤ) :
    SqAnProb (fun w => ¬sqMOrbitGood (SqMdRows ξ X w) C x) ≤
      SqMdMatrixErr (Fintype.card I) (Fintype.card I) (Fintype.card J) C k e r τ := by
  simp only [sqMOrbitGood,not_not]
  exact SqMdFails_prob hp (fun b _ _ _ => SqMdDominates_id I b) hs hj X

lemma sqMOrbitGoodBound (hs : sqMOrbitGood A C x) {u : UnitAddCircle}
    (hb : 0 < b) (hc : b ≤ C) (hx : b • u = 0) (hn : u ≠ 0)
    {v : I → ℤ} (hp : SqTwPrimitive b v) (hr : ∀ j, (b:ℤ) ∣ A j ⬝ᵥ v) :
    x < ∑ i, ‖v i • u‖^2 := by
  obtain ⟨i,rfl⟩ := SqMdGrid_exists hb hx
  let h := fun j => SqMdResidueCode i (v j)
  have he (j : I) : SqMdGrid (h j) = v j • SqMdGrid i := SqMdResidueCode_eq _ _
  have hw := SqMdWeight_lift hb hx hn hp he
  have hh := SqMdKernel_lift hb hx hr he
  by_contra! hle
  apply hs
  refine ⟨b,mem_Icc.mpr ⟨hb,hc⟩,i,h,hw,hh,?_⟩
  change (∑ j, ‖SqMdGrid (h j)‖^2) ≤ x
  simpa only [he] using hle

lemma sqMOrbitGoodSpectrum (hs : sqMOrbitGood A C x)
    {p : ℕ} (hp : p.Prime) (hc : p ≤ C)
    {h : I → Fin p} (hw : 0 < SqMdWeight h) (hh : SqMdKernel A h) :
    (SqMdSpectrum h x).card ≤ 1 := by
  let v : I → ℤ := fun i => (h i).val
  have hv : SqTwPrimitive p v := by
    intro q hq hqp
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    subst q
    obtain ⟨i,hi⟩ := card_pos.mp hw
    have hne := (mem_filter.mp hi).2
    exact ⟨i,fun hdiv => (h i).isLt.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (by unfold v at hdiv; exact_mod_cast hdiv : p ∣ (h i).val))⟩
  refine card_le_one.mpr ?_
  have h0 {u : UnitAddCircle} (hu : u ∈ SqMdSpectrum h x) : u=0 := by
    obtain ⟨hx,hz⟩ := (SqMdSpectrum_mem hp.pos).mp hu
    by_contra hn
    have hh' := sqMOrbitGoodBound hs hp.pos hc hx hn hv hh
    exact hh'.not_ge (by simpa only [SqMdOrbit,v,natCast_zsmul] using hz)
  exact fun _ h _ h' => (h0 h).trans (h0 h').symm

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {J I : Type} [Fintype I] [Fintype J] {C p : ℕ} {x : ℝ} {A : J → I → ℤ}

def sqMModMatrix (p : ℕ) (A : J → I → ℤ) : Matrix J I (ZMod p) :=
  Matrix.of fun j i => (A j i : ZMod p)

def sqMSingular (A : J → I → ℤ) (p : ℕ) : Prop :=
  ∃ v : I → ZMod p, v ≠ 0 ∧ sqMModMatrix p A *ᵥ v = 0

def sqMNontrivial (A : J → I → ℤ) (x : ℝ) (h : I → Fin p) : Prop :=
  (SqMdSpectrum h x).card ≤ 1 ∧ SqMdKernel A h

def sqMFinVec [NeZero p] (v : I → ZMod p) (i : I) : Fin p :=
  ⟨(v i).val, ZMod.val_lt _⟩

lemma sqMFinVecCast [NeZero p] (v : I → ZMod p) (i : I) :
    ((sqMFinVec v i).val : ZMod p) = v i := ZMod.natCast_zmod_val _

lemma sqMFinVecKernel [NeZero p] {v : I → ZMod p} (h : sqMModMatrix p A *ᵥ v = 0) :
    SqMdKernel A (sqMFinVec v) := by
  intro j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [SqMdDot,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sqMFinVecCast,
    mulVec,dotProduct,sqMModMatrix,of_apply,Pi.zero_apply] using congrFun h j

lemma sqMFinVecWeight [NeZero p] {v : I → ZMod p} (h : v ≠ 0) :
    0 < SqMdWeight (sqMFinVec v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun h0 => hi ?_⟩⟩
  rw [← sqMFinVecCast v i,h0,Nat.cast_zero,Pi.zero_apply]

lemma sqMSingularMany [DecidableEq I] (hp : p.Prime) (hc : p ≤ C)
    (hs : sqMOrbitGood A C x) (h : sqMSingular A p) :
    p-1 ≤ (univ.filter (sqMNontrivial (p:=p) A x)).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let f (z : ZMod p) := sqMFinVec (z • v)
  have hc' : (univ.erase (0:ZMod p)).card = p-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [← hc']
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    have hn : z • v ≠ 0 := by
      intro h0
      have hh := congrFun h0 i
      rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
      exact (mem_erase.mp hz).1 ((mul_eq_zero.mp hh).resolve_right hi)
    have hh := sqMFinVecKernel (show sqMModMatrix p A *ᵥ z • v = 0 by
      rw [mulVec_smul,he,smul_zero])
    exact mem_filter.mpr ⟨mem_univ _,sqMOrbitGoodSpectrum hs hp hc (sqMFinVecWeight hn) hh,hh⟩
  · intro z _ t _ he'
    have hh := congrArg (fun y : I → Fin p => ((y i).val : ZMod p)) he'
    simp only [f,sqMFinVecCast,Pi.smul_apply,smul_eq_mul] at hh
    exact mul_right_cancel₀ hi hh

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {J I Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq I] [DecidableEq J]
    [Nonempty Ω] {C p : ℕ} {x δ : ℝ} {ξ : Ω → ℤ}

lemma sqMNontrivialCost (hp : p.Prime) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (x : ℝ) (h : I → Fin p) :
    SqAnProb (fun w => sqMNontrivial (SqMdRows ξ X w) x h) ≤
      (1 / (p:ℝ) + Real.exp (-(8*δ*x))) ^ Fintype.card J := by
  by_cases hh : (SqMdSpectrum h x).card ≤ 1
  · refine (SqAnProb_mono (fun _ hw => hw.2)).trans
      ((SqMdKernel_prob_dense hp.pos hs X h x).trans ?_)
    gcongr
    exact_mod_cast hh
  · have he (w : J → I → Ω) : SqAnInd (sqMNontrivial (SqMdRows ξ X w) x h) = 0 :=
      SqAnInd_false (fun hw => hh hw.1)
    rw [SqAnProb,expect_eq_zero fun w _ => he w]
    positivity

lemma sqMSingularCost (hp : p.Prime) (hc : p ≤ C) (hs : SqMdSparse ξ δ)
    (X : J → I → ℤ) (x : ℝ) :
    ((p:ℝ)-1) * SqAnProb (fun w => sqMOrbitGood (SqMdRows ξ X w) C x ∧
        sqMSingular (SqMdRows ξ X w) p) ≤
      (p:ℝ)^Fintype.card I * (1 / (p:ℝ) + Real.exp (-(8*δ*x))) ^ Fintype.card J := by
  let f (w : J → I → Ω) (h : I → Fin p) := sqMNontrivial (SqMdRows ξ X w) x h
  have hh (w : J → I → Ω) : sqMOrbitGood (SqMdRows ξ X w) C x ∧ sqMSingular (SqMdRows ξ X w) p →
      (p:ℝ)-1 ≤ ∑ h, SqAnInd (f w h) := by
    intro hw
    rw [SqAnSum_ind, ← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.pos]
    exact_mod_cast sqMSingularMany hp hc hw.1 hw.2
  have hm := SqAnProb_markov _ (fun w => ∑ h, SqAnInd (f w h))
    (fun _ => sum_nonneg fun _ _ => SqAnInd_nonneg _) hh
  rw [expect_sum_comm] at hm
  refine hm.trans ((sum_le_sum (s:=univ) (fun h _ => sqMNontrivialCost hp hs X x h)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

end


section
open Finset
open scoped Classical BigOperators

lemma sqMTelescope (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ Icc 2 n, 1 / ((p:ℝ)*(p-1))) = 1 - 1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have hh : n+1 ∉ Icc 2 n := by simp
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [he,sum_insert hh,ih,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    <;> ring

lemma sqMPrimeSum (n : ℕ) :
    (∑ p ∈ n.primesLE, 1 / ((p:ℝ)*(p-1))) ≤ 11/12 := by
  have hn : (4:ℕ) ∉ n.primesLE :=
    fun h => (by decide : ¬ Nat.Prime 4) (Nat.mem_primesLE.mp h).2
  have hs : insert 4 n.primesLE ⊆ Icc 2 (max n 4) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_Icc.mpr ⟨by decide,le_max_right _ _⟩
    obtain ⟨hh,hp⟩ := Nat.mem_primesLE.mp hi
    exact mem_Icc.mpr ⟨hp.two_le,hh.trans (le_max_left _ _)⟩
  have hh : (∑ p ∈ insert 4 n.primesLE, 1 / ((p:ℝ)*(p-1))) ≤
      1-1/((max n 4:ℕ):ℝ) := by
    rw [← sqMTelescope _ (by omega)]
    refine sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => ?_)
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have : 0 ≤ (i:ℝ)-1 := by linarith
    positivity
  rw [sum_insert hn,Nat.cast_ofNat] at hh
  linarith [show (0:ℝ) ≤ 1/((max n 4:ℕ):ℝ) by positivity]

lemma sqMRankStep {p C i j : ℕ} {ε u : ℝ} (hp : 0 < p) (hpc : p ≤ C)
    (hj : j = i+1) (he : 0 ≤ ε) (hh : (1+C*ε)^j ≤ 101/100)
    (h : ((p:ℝ)-1)*u ≤ (p:ℝ)^i * (1/p+ε)^j) (hp1 : 1 < p) :
    u ≤ (101/100) * (1 / ((p:ℝ)*(p-1))) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 : (1:ℝ) < p := by exact_mod_cast hp1
  have h2 := mul_le_mul_of_nonneg_left h hp'.le
  rw [←mul_assoc (p:ℝ) ((p:ℝ)^i), ←pow_succ',←hj,←mul_pow,mul_add,
    mul_one_div,div_self hp'.ne'] at h2
  have h3 : (1+p*ε)^j ≤ (1+C*ε)^j := by gcongr
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < (p:ℝ)*(p-1))]
  linarith only [h2.trans (h3.trans hh)]

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {J I Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq I] [DecidableEq J]
    [Nonempty Ω] {C k e r L : ℕ} {x δ τ y : ℝ} {ξ : Ω → ℤ}

def sqMAllRank (C : ℕ) (A : J → I → ℤ) := ∀ p : ℕ, p.Prime → p ≤ C → ¬ sqMSingular A p

lemma sqMRankFailure (hs : SqMdSparse ξ δ)
    (hj : Fintype.card J = Fintype.card I + 1)
    (hp : SqMdRates C k e r L δ τ x y)
    (hh : (1+C*Real.exp (-(8*δ*x)))^Fintype.card J ≤ 101/100)
    (X : J → I → ℤ) :
    SqAnProb (fun w => ¬sqMAllRank C (SqMdRows ξ X w)) ≤
      SqMdMatrixErr (Fintype.card I) (Fintype.card I) (Fintype.card J) C k e r τ +
        101/100 * (11/12) := by
  let Q (p : ℕ) (w : J → I → Ω) :=
    sqMOrbitGood (SqMdRows ξ X w) C x ∧ sqMSingular (SqMdRows ξ X w) p
  let T (w : J → I → Ω) := ¬sqMOrbitGood (SqMdRows ξ X w) C x
  have hb (p : ℕ) (h : p ∈ C.primesLE) :
      SqAnProb (Q p) ≤ 101/100 * (1 / ((p:ℝ)*(p-1))) := by
    obtain ⟨hl,ha⟩ := Nat.mem_primesLE.mp h
    exact sqMRankStep ha.pos hl hj (Real.exp_pos _).le hh
      (sqMSingularCost ha hl hs X x) ha.one_lt
  have hc : SqAnProb (fun w => ∃ p ∈ C.primesLE, Q p w) ≤ 101/100 * (11/12) := by
    refine (SqAnProb_union _ _).trans ((sum_le_sum hb).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sqMPrimeSum C) (by norm_num)
  refine le_trans ?_ (add_le_add (sqMOrbitGoodProb hp hs (by omega) X) hc)
  unfold SqAnProb
  rw [← expect_add_distrib]
  refine expect_le_expect fun w _ => le_trans (SqAnInd_mono ?_) (SqAnInd_or _ _)
  intro h
  by_cases ht : T w
  · exact Or.inl ht
  right
  unfold sqMAllRank at h
  push Not at h
  obtain ⟨p,hp',hl,hp''⟩ := h
  exact ⟨p,Nat.mem_primesLE.mpr ⟨hl,hp'⟩,not_not.mp ht,hp''⟩

end


section
open Finset
open scoped Classical BigOperators

variable {J I Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq I] [DecidableEq J]
    [Nonempty Ω] {C k e r L : ℕ} {x δ τ y : ℝ} {ξ : Ω → ℤ}

def sqMRectangle (A : J → I → ℤ) (C : ℕ) (x : ℝ) :=
  sqMOrbitGood A C x ∧ sqMAllRank C (Function.swap A)

def sqMTranspose (J I Ω : Type) : (J → I → Ω) ≃ (I → J → Ω) where
  toFun := Function.swap
  invFun := Function.swap
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma sqMRectangleProb (hs : SqMdSparse ξ δ)
    (hj : Fintype.card I = Fintype.card J + 1)
    (hp : SqMdRates C k e r L δ τ x y)
    (hh : (1+C*Real.exp (-(8*δ*x)))^Fintype.card I ≤ 101/100)
    (h1 : SqMdMatrixErr (Fintype.card I) (Fintype.card I) (Fintype.card J) C k e r τ ≤ 1/100)
    (h2 : SqMdMatrixErr (Fintype.card J) (Fintype.card J) (Fintype.card I) C k e r τ ≤ 1/100)
    (X : J → I → ℤ) :
    1/20 ≤ SqAnProb (fun w => sqMRectangle (SqMdRows ξ X w) C x) := by
  let T (w : J → I → Ω) := sqMAllRank C (Function.swap (SqMdRows ξ X w))
  let S (w : J → I → Ω) := sqMOrbitGood (SqMdRows ξ X w) C x
  have he : SqAnProb (fun w => ¬T w) =
      SqAnProb (fun w => ¬sqMAllRank C (SqMdRows ξ (Function.swap X) w)) :=
    Fintype.expect_equiv (sqMTranspose J I Ω) _ _ fun _ => rfl
  have ht := he.le.trans (sqMRankFailure hs hj hp hh (Function.swap X))
  have hs' := (sqMOrbitGoodProb hp hs hj.le X).trans h1
  have h : (1:ℝ) ≤ SqAnProb (fun w => sqMRectangle (SqMdRows ξ X w) C x) +
      (SqAnProb (fun w => ¬S w) + SqAnProb (fun w => ¬T w)) := by
    unfold SqAnProb
    rw [← expect_add_distrib, ← expect_add_distrib]
    apply le_expect univ_nonempty
    intro w _
    change (1:ℝ) ≤ SqAnInd (S w ∧ T w) + _
    by_cases h : S w <;> by_cases ht : T w <;> simp [SqAnInd,h,ht] <;> norm_num
  unfold S at h
  linarith only [h,ht,h2,hs']

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {J I Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] [DecidableEq I]
    [Nonempty Ω] {C b : ℕ} {x δ ε : ℝ} {ξ : Ω → ℤ}

lemma sqMPolyAbsolute {Y : Ω → ℤ} (h : SqMdPoly Y C ε) (he : 0 ≤ ε)
    (hb : 0 < b) (hc : b ≤ C) :
    |SqAnProb (fun w => b ∣ (Y w).natAbs) - 1/(b:ℝ)| ≤ ε := by
  haveI : NeZero b := ⟨hb.ne'⟩
  let f (k : Fin b) := 𝔼 w, SqMdE (Y w • k.val • SqMdRoot b)
  have hh : ((SqAnProb (fun w => b ∣ (Y w).natAbs) : ℝ) : ℂ) = 𝔼 k, f k := by
    have hu (w : Ω) : SqAnInd (b ∣ (Y w).natAbs) = SqMdInd ((b:ℤ) ∣ Y w) := by
      rw [Int.natCast_dvd]; rfl
    simp only [SqAnProb,hu,Complex.ofReal_expect,SqMdMod_expand hb,f]
    rw [expect_comm]
  have h1 : (((1/(b:ℝ)):ℝ):ℂ) = 𝔼 k : Fin b, if k.val=0 then (1:ℂ) else 0 := by
    have hx (k : Fin b) : k.val = 0 ↔ k = ⟨0,hb⟩ := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [hx]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,hh,h1, ← expect_sub_distrib]
  refine (SqMdExpectNorm _).trans (expect_le univ_nonempty fun k _ => ?_)
  by_cases hk : k.val = 0
  · simp [f,hk,SqMdE_zero,he]
  rw [ite_eq_right hk,sub_zero]
  exact h _ (SqMdRoot_ne k hk) ⟨b,hb,hc,by rw [smul_comm,SqMdRoot_kill hb,smul_zero]⟩

lemma sqMRowPoly {A : J → I → ℤ} {v : I → ℤ}
    (hs : sqMOrbitGood A C x) (hξ : SqMdSparse ξ δ)
    (hp : ∀ b, 0 < b → b ≤ C → SqTwPrimitive b v)
    (hr : ∀ j, A j ⬝ᵥ v = 0) (X : I → ℤ) :
    SqMdPoly (fun w => SqMdRow ξ X w ⬝ᵥ v) C (Real.exp (-(8*δ*x))) := by
  rintro u hn ⟨b,hb,hc,hx⟩
  have hg := sqMOrbitGoodBound hs hb hc hx hn (hp _ hb hc) (fun j => by rw [hr]; simp)
  obtain ⟨i,rfl⟩ := SqMdGrid_exists hb hx
  let h := fun j => SqMdResidueCode i (v j)
  have he (j : I) : SqMdGrid (h j) = v j • SqMdGrid i := SqMdResidueCode_eq _ _
  have hm (r : I → ℤ) : (r ⬝ᵥ v) • SqMdGrid i = SqMdDot h r • SqMdRoot b := by
    rw [SqMdDot, sum_smul, dotProduct, sum_smul]
    exact sum_congr rfl fun j _ => by
      rw [mul_smul,mul_smul,natCast_zsmul]
      exact congrArg (fun z : UnitAddCircle => r j • z) (he j).symm
  simp_rw [hm]
  refine (SqMdRow_decay hξ X h _).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hξ.1)
  change x ≤ ∑ j, ‖SqMdGrid (h j)‖^2
  simpa only [he] using hg.le

end



section
open Finset Matrix
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {F : Type} [CommRing F]

abbrev sqMOther {I : Type} (r : I) := {i : I // i ≠ r}

def sqMDrop {α : Type} (r : I) (A : I → α) : sqMOther r → α := fun i => A i.val

lemma sqMOtherCard (r : I) :
    Fintype.card I = Fintype.card (sqMOther r) + 1 := by
  have h := Fintype.card_subtype_compl (α:=I) (fun i => i=r)
  rw [Fintype.card_subtype_eq] at h
  have hc : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [h]
  omega

def sqMCofactor (r : I) (A : Matrix I I F) : I → F :=
  fun i => A.adjugate i r

lemma sqMDetRow (r : I) (A : Matrix I I F) (v : I → F) :
    (A.updateRow r v).det = v ⬝ᵥ sqMCofactor r A := by
  have he := congrFun (cramer_eq_adjugate_mulVec Aᵀ v) r
  rw [cramer_apply,← adjugate_transpose,←det_transpose,←updateRow_transpose,transpose_transpose] at he
  rw [he,dotProduct_comm]
  rfl

lemma sqMCofactorKernel (r : I) (A : Matrix I I F) (j : sqMOther r) :
    sqMDrop r A j ⬝ᵥ sqMCofactor r A = 0 := by
  change (A * A.adjugate) j.val r = 0
  rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply_ne j.prop,smul_zero]

lemma sqMCompleteRow (A : Matrix I I F) (v y : I → F) (r : I) :
    v ᵥ* (A.updateRow r y) =
      v r • y + ∑ j : sqMOther r, v j.val • A j.val := by
  funext k
  rw [vecMul_apply,dotProduct,← sum_erase_add _ _ (mem_univ r),add_comm,
    Pi.add_apply, Finset.sum_apply]
  have he (i : I) : i ∈ univ.erase r ↔ i ≠ r := by simp
  rw [sum_subtype _ he]
  simp only [col,transpose_apply,updateRow_self,Pi.smul_apply,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [updateRow_ne i.prop]

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {C p : ℕ}

lemma sqMCompleteArithmetic {K : Type} [Field K] (a b : K) (h : a ≠ 0) :
    -a⁻¹ * -(a*b) = b := by rw [neg_mul_neg,←mul_assoc,inv_mul_cancel₀ h,one_mul]

lemma sqMCompleteMod (hp : p.Prime) (r : I) (A : Matrix I I ℤ)
    (h : ¬sqMSingular (Function.swap (sqMDrop r A)) p) :
    ∃ y : I → ZMod p, ((sqMModMatrix p A).updateRow r y).det ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let M := sqMModMatrix p A
  let F (c : sqMOther r → ZMod p) := ∑ j : sqMOther r, c j • M j.val
  have hf : ¬ Function.Surjective F := by
    intro hs
    have hc := Fintype.card_le_of_surjective F hs
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card] at hc
    exact hc.not_gt (Nat.pow_lt_pow_right hp.one_lt (by rw [sqMOtherCard r]; omega))
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨y,hy⟩ := hf
  have hker (v : I → ZMod p) (hv : v ᵥ* M.updateRow r y = 0) : v=0 := by
    have he : v r • y + F (sqMDrop r v) = 0 := by
      rw [sqMCompleteRow] at hv
      exact hv
    have hz : v r = 0 := by
      by_contra ht
      apply hy (fun i => (-(v r)⁻¹) * v i.val)
      have hh : F (sqMDrop r v) = -(v r • y) := eq_neg_of_add_eq_zero_right he
      calc
        _ = (-(v r)⁻¹) • F (sqMDrop r v) := by
          simp only [F,sqMDrop,smul_sum,smul_smul]
        _ = _ := by
          rw [hh]
          funext i
          simp only [Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
          exact sqMCompleteArithmetic _ _ ht
    rw [hz,zero_smul,zero_add] at he
    have hv' : sqMDrop r v = 0 := by
      by_contra hn
      apply h
      refine ⟨sqMDrop r v,hn,?_⟩
      funext j
      have hh := congrFun he j
      simpa only [F,M,sqMModMatrix,of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        mulVec,dotProduct,Function.swap,sqMDrop,Pi.zero_apply,mul_comm] using hh
    funext j
    by_cases hj : j=r
    · simpa [hj] using hz
    · exact congrFun hv' ⟨j,hj⟩
  have hu : IsUnit (M.updateRow r y) := vecMul_injective_iff_isUnit.mp (by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    rwa [sub_vecMul,sub_eq_zero])
  exact ⟨y,((isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

lemma sqMCofactorPrimitive {r : I} {A : Matrix I I ℤ}
    (h : sqMAllRank C (Function.swap (sqMDrop r A))) {b : ℕ}
    (hb : 0 < b) (hc : b ≤ C) :
    SqTwPrimitive b (sqMCofactor r A) := by
  intro p hp hpb
  obtain ⟨y,hy⟩ := sqMCompleteMod hp r A (h p hp ((Nat.le_of_dvd hb hpb).trans hc))
  by_contra! hz
  have hm : sqMModMatrix p A = (Int.castRingHom (ZMod p)).mapMatrix A := rfl
  have he (j : I) : sqMCofactor r (sqMModMatrix p A) j = 0 := by
    unfold sqMCofactor
    rw [hm,← RingHom.map_adjugate]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz j)
  rw [sqMDetRow] at hy
  exact hy (sum_eq_zero (fun j _ => by rw [he,mul_zero]))

end



section
open Finset Matrix
open scoped Classical BigOperators

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    {C n L : ℕ} {x δ : ℝ} {ξ : Ω → ℤ}

lemma sqMDropExpect (i : I) (f : (sqMOther i → Ω) → ℝ) :
    (𝔼 w : I → Ω, f (sqMDrop i w)) = 𝔼 z, f z := by
  let e : (I → Ω) ≃ Ω × (sqMOther i → Ω) :=
    ((Equiv.optionSubtypeNe i).symm.arrowCongr (Equiv.refl Ω)).trans
      (Equiv.piOptionEquivProd (β := fun _ => Ω))
  rw [Fintype.expect_equiv e (fun w => f (sqMDrop i w)) (fun z => f z.2) (fun _ => rfl),SqMdExpectProd]
  simp only [Fintype.expect_const]

lemma sqMUpdateRows (i : I) (X : I → I → ℤ) (ξ : Ω → ℤ) (w : I → I → Ω) (z : I → Ω) :
    Matrix.of (SqMdRows ξ X (Function.update w i z)) =
      (Matrix.of (SqMdRows ξ X w)).updateRow i (SqMdRow ξ (X i) z) := by
  ext j k
  by_cases hj : j=i
  · subst j
    simp [SqMdRows]
  rw [updateRow_ne hj]
  simp [SqMdRows,hj]

lemma sqMRoughStep (hξ : SqMdSparse ξ δ)
    (hn : 0 < n) (hc : n^L ≤ C)
    (hcost : Real.exp (-(8*δ*x)) * ((n:ℝ)+1)^L + (1/2:ℝ)^L * (n:ℝ)^2 ≤ 1/(2*n))
    (i : I) (X : I → I → ℤ) (w : I → I → Ω)
    (ha : sqMRectangle (sqMDrop i (SqMdRows ξ X w)) C x) :
    1/(2*(n:ℝ)) ≤ SqAnProb (fun z => SqTwRough n
      (Matrix.of (SqMdRows ξ X (Function.update w i z))).det.natAbs) := by
  let M := Matrix.of (SqMdRows ξ X w)
  have he : SqMdPoly (fun z =>
      (Matrix.of (SqMdRows ξ X (Function.update w i z))).det) C (Real.exp (-(8*δ*x))) := by
    simp only [sqMUpdateRows,sqMDetRow]
    exact sqMRowPoly ha.1 hξ (fun _ hb hc' =>
      sqMCofactorPrimitive (A:=M) (r:=i) ha.2 hb hc') (sqMCofactorKernel i M) _
  exact sqMSievePrimes hn (Real.exp_pos _).le
    (fun b hb hl => sqMPolyAbsolute he (Real.exp_pos _).le hb (hl.trans hc)) hcost

end




section
open Finset Matrix
open scoped Classical BigOperators

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    {C n L k e r b : ℕ} {x δ τ y : ℝ} {ξ : Ω → ℤ}

lemma sqMRoughProb (hξ : SqMdSparse ξ δ)
    (hn : 0 < n) (hc : n^L ≤ C)
    (hcost : Real.exp (-(8*δ*x)) * ((n:ℝ)+1)^L + (1/2:ℝ)^L * (n:ℝ)^2 ≤ 1/(2*n))
    (hp : SqMdRates C k e r b δ τ x y)
    (hh : (1+C*Real.exp (-(8*δ*x)))^Fintype.card I ≤ 101/100)
    (h1 : SqMdMatrixErr (Fintype.card I) (Fintype.card I) (Fintype.card I-1) C k e r τ ≤ 1/100)
    (h2 : SqMdMatrixErr (Fintype.card I-1) (Fintype.card I-1) (Fintype.card I) C k e r τ ≤ 1/100)
    (i : I) (X : I → I → ℤ) :
    1/(40*(n:ℝ)) ≤ SqAnProb (fun w => SqTwRough n (Matrix.of (SqMdRows ξ X w)).det.natAbs) := by
  let f (z : sqMOther i → I → Ω) := sqMRectangle (SqMdRows ξ (sqMDrop i X) z) C x
  have he : Fintype.card I - 1 = Fintype.card (sqMOther i) := by
    have := sqMOtherCard i
    omega
  rw [he] at h1 h2
  have hf : 1/20 ≤ SqAnProb f :=
    sqMRectangleProb hξ (sqMOtherCard i) hp hh h1 h2 (sqMDrop i X)
  have he' : (𝔼 w : I → I → Ω, SqAnInd (f (sqMDrop i w))) = SqAnProb f :=
    sqMDropExpect i (fun z => SqAnInd (f z))
  rw [← he'] at hf
  unfold SqAnProb
  rw [SqMdReplace i]
  rw [show (1:ℝ)/(40*n) = 1/(2*n)*(1/20) by ring]
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1/(2*(n:ℝ)))).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun w _ => ?_
  by_cases ha : f (sqMDrop i w)
  · rw [SqAnInd_true ha,mul_one]
    exact sqMRoughStep hξ hn hc hcost i X w ha
  · rw [SqAnInd_false ha,mul_zero]
    exact expect_nonneg fun _ _ => SqAnInd_nonneg _

end




section
open Finset
open scoped Classical BigOperators

variable {C k e r a d : ℕ} {τ T δ x : ℝ}

lemma sqMErrorMonotone (hC : 0 < C) (ha : 0 < a)
    (h : SqMdMatrixErr d a d C k e r τ ≤ 1/100)
    {i j b : ℕ} (hi : d ≤ i) (hj : d ≤ j) (hb : b ≤ a) :
    SqMdMatrixErr i b j C k e r τ ≤ 1/100 := by
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hx : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 0 ≤ SqMdThinErr a d C τ := by
    unfold SqMdThinErr
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have h2 : 0 ≤ SqMdStructuredErr d C k e r := by unfold SqMdStructuredErr; positivity
  have h3 : SqMdThinErr a d C τ + SqMdStructuredErr d C k e r ≤ 1/100 := by
    refine le_trans ?_ h
    unfold SqMdMatrixErr SqMdOneErr
    refine le_trans (add_le_add (le_refl _) (le_mul_of_one_le_left h2 hc)) ?_
    exact le_mul_of_one_le_left (add_nonneg h1 (by positivity)) hc
  have ht : 0 ≤ τ := by
    by_contra! hneg
    have hh : 1 ≤ Real.exp (-(d*τ)) :=
      Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le))
    have hg := one_le_mul_of_one_le_of_one_le hx (one_le_mul_of_one_le_of_one_le hc hh)
    have he := SqMdExp_pair hg
    unfold SqMdThinErr at h3
    linarith
  have hr : 12/(r:ℝ) ≤ 1 := by
    by_contra! hgt
    have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=k+e+2) hc)
      (one_le_pow₀ (n:=d) hgt.le)
    unfold SqMdStructuredErr at h3
    linarith
  refine le_trans ?_ h
  unfold SqMdMatrixErr SqMdOneErr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add
  · unfold SqMdThinErr
    gcongr
  · unfold SqMdStructuredErr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hr hi) (by positivity)) (by positivity)

lemma sqMExpCost (ht : 100 ≤ T) :
    Real.exp (-(5*T)) ≤ 1/100 := by
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((by linarith : 100 ≤ 5*T+1).trans
    (Real.add_one_le_exp _))

lemma sqMRoughRates (ht : 100 ≤ T) (hc : 0 < C) (hC : (C:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ ((d-1:ℕ):ℝ))
    (hd' : 0 < d) (ha : (d:ℝ) ≤ Real.exp T) :
    ∃ k e r L : ℕ, ∃ τ y : ℝ, SqMdRates C k e r L δ τ x y ∧
      SqMdMatrixErr d d (d-1) C k e r τ ≤ 1/100 ∧
      SqMdMatrixErr (d-1) (d-1) d C k e r τ ≤ 1/100 := by
  obtain ⟨k,e,r,L,τ,y,h1,h2⟩ :=
    SqMdRates_choice (by linarith : 1 ≤ T) hc hC hδ hδ' hx hd ha
  exact ⟨k,e,r,L,τ,y,h1,sqMErrorMonotone hc hd' (h2.trans (sqMExpCost ht))
    (by omega) le_rfl le_rfl,sqMErrorMonotone hc hd' (h2.trans (sqMExpCost ht))
    le_rfl (by omega) (by omega)⟩

end


section
open Finset Matrix
open scoped Classical BigOperators

variable {n L d C : ℕ} {T δ x : ℝ}

lemma sqMDualExp (ht : 100 ≤ T) (hx : T ≤ δ*x) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ Real.exp T) (hb' : b ≤ Real.exp T) :
    a * (b * Real.exp (-(8*δ*x))) ≤ 1/200 := by
  calc
    _ ≤ Real.exp T * (Real.exp T * Real.exp (-(8*T))) := by
      exact mul_le_mul ha' (mul_le_mul hb' (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-(6*T)) := by rw [← Real.exp_add, ←Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        ((by linarith : 200 ≤ 6*T+1).trans (Real.add_one_le_exp _))

lemma sqMRankBudget (ht : 100 ≤ T) (hx : T ≤ δ*x)
    (hd : (d:ℝ) ≤ Real.exp T) (hc : (C:ℝ) ≤ Real.exp T) :
    (1+C*Real.exp (-(8*δ*x)))^d ≤ 101/100 := by
  let u := C * Real.exp (-(8*δ*x))
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : d*u ≤ 1/200 := sqMDualExp ht hx (by positivity) (by positivity) hd hc
  change (1+u)^d ≤ _
  calc
    _ ≤ (Real.exp u)^d := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) d
    _ = Real.exp (d*u) := (Real.exp_nat_mul u d).symm
    _ ≤ _ := by linarith [SqMdExp_small (show 0 ≤ d*u by positivity) (by linarith)]

lemma sqMSieveBudget (ht : 100 ≤ T) (hx : T ≤ δ*x) (hn : 0 < n)
    (hn' : (n:ℝ) ≤ Real.exp T) (hc : (n+1:ℝ)^L ≤ Real.exp T)
    (hL : 4*(n:ℝ)^3 ≤ 2^L) :
    Real.exp (-(8*δ*x)) * ((n:ℝ)+1)^L + (1/2:ℝ)^L * (n:ℝ)^2 ≤ 1/(2*n) := by
  have he := sqMDualExp ht hx (by positivity) (by positivity) hn' hc
  have h1 : Real.exp (-(8*δ*x)) * ((n:ℝ)+1)^L ≤ 1/(4*n) := by
    rw [le_div_iff₀ (by positivity : 0 < 4*(n:ℝ))]
    linarith only [he]
  have h2 : (1/2:ℝ)^L * (n:ℝ)^2 ≤ 1/(4*n) := by
    rw [div_pow,one_pow]
    field_simp
    linarith only [hL]
  refine le_trans (add_le_add h1 h2) ?_
  exact le_of_eq (by ring)

variable {I Ω : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    {ξ : Ω → ℤ}

lemma sqMRoughBudget (hξ : SqMdSparse ξ δ)
    (ht : 100 ≤ T) (hδ : 0 < δ)
    (hd : 10^10*T*(T/δ) ≤ ((Fintype.card I-1:ℕ):ℝ))
    (ha : (Fintype.card I:ℝ) ≤ Real.exp T)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ Real.exp T) (hc : (n+1:ℝ)^L ≤ Real.exp T)
    (hL : 4*(n:ℝ)^3 ≤ 2^L) (X : I → I → ℤ) :
    1/(40*(n:ℝ)) ≤ SqAnProb (fun w => SqTwRough n (Matrix.of (SqMdRows ξ X w)).det.natAbs) := by
  have hx : T ≤ δ*(T/δ) := by rw [mul_div_cancel₀ _ hδ.ne']
  have hc' : (↑((n+1)^L:ℕ):ℝ) ≤ Real.exp T := by push_cast; exact hc
  obtain ⟨k,e,r,b,τ,y,h1,h2,h3⟩ :=
    sqMRoughRates ht (by positivity) hc' hδ hξ.2.1 hx hd Fintype.card_pos ha
  exact sqMRoughProb hξ hn (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (sqMSieveBudget ht hx hn hn' hc hL) h1 (sqMRankBudget ht hx ha hc') h2 h3
    (Classical.arbitrary I) X

end




section
open Filter Finset

section

variable {α R δ : ℝ} {a d q B t C : ℕ}

lemma SqMdDiv_lower {u : ℝ} (hb : 0 < B) (h : (u+1)*(B:ℝ)^3 ≤ q) :
    u ≤ ((q/B^3:ℕ):ℝ) := by
  have hm : (↑(q % B^3):ℝ) < (B:ℝ)^3 := by exact_mod_cast Nat.mod_lt q (pow_pos hb 3)
  have he : (↑(q % B^3):ℝ) + (B:ℝ)^3 * (↑(q / B^3):ℝ) = q := by
    exact_mod_cast Nat.mod_add_div q (B^3)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (B:ℝ)^3 by positivity)
  linarith

lemma SqMdBlock_large (hα : 0 < α) (hR : 0 ≤ R) :
    ∀ᶠ t : ℕ in atTop, R*(t:ℝ)^(α/20) ≤ ((SqMdQ α t / (SqMdB α t)^3:ℕ):ℝ) := by
  filter_upwards [SqMdQ_bounds hα, SqMdB_bounds hα, eventually_ge_atTop (1:ℕ),
    SqMdPower_const (show α/20 + (α/100)*3 < α by linarith) (16*(R+1))]
    with t hq hb ht hh
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he : (1:ℝ) ≤ (t:ℝ)^(α/20) := Real.one_le_rpow ht' (by linarith)
  apply SqMdDiv_lower (lt_of_lt_of_le (by decide : 0 < 2) hb.2.2.1)
  have hs : (t:ℝ)^(α/20 + (α/100)*3) =
      (t:ℝ)^(α/20) * ((t:ℝ)^(α/100))^3 := by
    rw [Real.rpow_add (by linarith : (0:ℝ) < t), Real.rpow_mul (by positivity)]
    norm_num
  rw [hs] at hh
  refine le_trans (b := ((R+1)*(t:ℝ)^(α/20)) * (2*(t:ℝ)^(α/100))^3) ?_ ?_
  · exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hb.2.1 3)
      (by positivity) (by positivity)
  · linarith [hq.2.1]

lemma SqMdMatrix_scale (hα : 0 < α) :
    ∀ᶠ t : ℕ in atTop, ∀ (d : ℕ) (δ : ℝ), 0 < δ → (t:ℝ)^(α/20) ≤ 2*(d*δ) →
      10^10 * SqMdT t * (SqMdT t/δ) ≤ d := by
  filter_upwards [SqMdPolylog (show 0 < α/20 by linarith) (2*10^10) 10] with t ht
  intro d δ hd hd'
  rw [← mul_div_assoc, div_le_iff₀ hd]
  unfold SqMdT
  linarith

lemma SqMdB_le_power (hα : 0 < α) (hα' : α ≤ 1) (hC : 0 < C) :
    ∀ᶠ t : ℕ in atTop, SqMdB α t ≤ t^C := by
  filter_upwards [SqMdB_bounds hα, SqMdQ_bounds hα, eventually_ge_atTop (1:ℕ)]
    with t hb hq ht
  refine hb.2.2.2.trans ?_
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hc : α ≤ (C:ℝ) := hα'.trans (by exact_mod_cast hC)
  have hh := hq.2.2.trans (Real.rpow_le_rpow_of_exponent_le ht' hc)
  rw [Real.rpow_natCast] at hh
  exact_mod_cast hh




theorem SqMdReady_eventually (hα : 0 < α) (hα' : α ≤ 1) (hC : 0 < C)
    (hR : 0 ≤ R) :
    ∀ᶠ t : ℕ in atTop, ∀ (d a : ℕ) (δ : ℝ), 0 < a → (a:ℝ) ≤ R*d → 0 < δ →
      d*δ ≤ 2*(t:ℝ)^(α/20) →
      SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) (SqMdT t/δ/a) := by
  filter_upwards [SqMdBlock_large hα (show 0 ≤ 2*R by positivity),
    SqMdB_le_power hα hα' hC, SqMdB_bounds hα, SqMdLog_eventually 1,
    SqMdExp_poly (C*2)] with t hq hb hb' ht he
  intro d a δ ha har hδ hd
  have hq' := hb'.2.2.1.trans hb'.2.2.2
  have ht' : 0 ≤ SqMdT t := pow_nonneg (by linarith) _
  refine SqMdReady_base (by omega) hb'.2.2.1 hb ht' ?_ hδ ha (le_trans ?_ hq)
  · rw [Nat.cast_pow, ← pow_mul]
    exact he
  · have hh := mul_le_mul_of_nonneg_right har hδ.le
    linarith [mul_le_mul_of_nonneg_left hd hR]

end
end


section
open Filter Finset
open scoped Classical BigOperators

lemma sqMSieveDepth {U T : ℝ} (hu : 1 ≤ U) (ht : 28*U^2 ≤ T)
    {n : ℕ} (hn : (n:ℝ) ≤ Real.exp U) :
    ∃ L : ℕ, (n+1:ℝ)^L ≤ Real.exp T ∧ 4*(n:ℝ)^3 ≤ 2^L := by
  let k := ⌈6*U⌉₊
  have hk : 6*U ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 7*U := by
    have hh : (k:ℝ) < 6*U+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h2 := SqMdExp_pair hu
  refine ⟨2*k,?_,?_⟩
  · have hh : n+1 ≤ Real.exp (U+U) := by
      rw [Real.exp_add]
      nlinarith
    refine (pow_le_pow_left₀ (by positivity) hh (2*k)).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ U by linarith)]
  · have h4 : 4 ≤ Real.exp (U+U) := by rw [Real.exp_add]; nlinarith
    calc
      _ ≤ Real.exp (U+U) * (Real.exp U)^3 :=
        mul_le_mul h4 (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp ((k:ℝ)*1) := by
        rw [←Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_nat_mul,pow_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

def sqMSievePower (t n : ℕ) : Prop :=
  100 ≤ SqMdT t ∧ (n:ℝ) ≤ Real.exp (SqMdT t) ∧
  ∃ L : ℕ, (n+1:ℝ)^L ≤ Real.exp (SqMdT t) ∧ 4*(n:ℝ)^3 ≤ 2^L

lemma sqMSievePowerEventually (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n ≤ t^K, sqMSievePower t n := by
  filter_upwards [SqMdLog_eventually 100, SqMdLog_eventually (28*((K:ℝ)+1)^2),
    SqMdExp_poly K, eventually_gt_atTop (0:ℕ)] with t h1 h2 h3 ht
  intro n hn
  let z := Real.log (t:ℝ)
  have hz : 1 ≤ z := by unfold z; linarith
  have hz' : 0 ≤ z := by linarith
  have hn' : (n:ℝ) ≤ (t:ℝ)^K := by exact_mod_cast hn
  have he : (n:ℝ) ≤ Real.exp (((K:ℝ)+1)*z) := by
    refine hn'.trans ?_
    rw [←Real.exp_log (pow_pos (show (0:ℝ)<t by positivity) K),Real.log_pow,Real.exp_le_exp]
    change (K:ℝ)*z ≤ _
    exact mul_le_mul_of_nonneg_right (by linarith) hz'
  have he' : (z:ℝ) ≤ z^5 := by simpa using pow_le_pow_right₀ hz (by decide : 1 ≤ 5)
  refine ⟨le_trans h1 he',hn'.trans h3,sqMSieveDepth
    (one_le_mul_of_one_le_of_one_le (by simp) hz) ?_ he⟩
  change 28*((K:ℝ)+1)^2 ≤ z at h2
  change _ ≤ z^5
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg z),
    pow_le_pow_right₀ hz (by decide : 3 ≤ 5)]

end




section
open Filter Finset Matrix
open scoped Classical BigOperators

def sqMRoughAt (t K : ℕ) (α : ℝ) : Prop :=
  ∀ (I Ω : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    (ξ : Ω → ℤ) (δ : ℝ), SqMdSparse ξ δ →
    Fintype.card I ≤ t^K → (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ) →
    ∀ n : ℕ, 0 < n → n ≤ t^K → ∀ X : I → I → ℤ,
      1/(40*(n:ℝ)) ≤ SqAnProb (fun w => SqTwRough n (Matrix.of (SqMdRows ξ X w)).det.natAbs)

theorem sqMRoughEventually {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, sqMRoughAt t K α := by
  filter_upwards [sqMSievePowerEventually K,SqMdExp_poly K, SqMdLog_eventually 1,
    SqMdPolylog (show 0 < α/20 by linarith) (4*10^10) 10,
    eventually_gt_atTop (0:ℕ)] with t hs he hh hg ht
  intro I Ω _ _ _ _ _ ξ δ hξ hi hd n hn hl X
  obtain ⟨hT,hn',L,hc,hL⟩ := hs n hl
  have hδ : 0 < δ := pos_of_mul_pos_right
    (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hd) (by norm_num)) (Nat.cast_nonneg _)
  have he' : (Fintype.card I:ℝ) ≤ Real.exp (SqMdT t) :=
    (show (Fintype.card I:ℝ) ≤ (t:ℝ)^K by exact_mod_cast hi).trans he
  refine sqMRoughBudget hξ hT hδ ?_ he' hn hn' hc hL X
  rw [← mul_div_assoc,div_le_iff₀ hδ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  have hz : (1:ℝ) ≤ (Real.log (t:ℝ))^10 := one_le_pow₀ hh
  unfold SqMdT
  linarith only [hz,hg,hd,hξ.2.1]

variable {B I Ω : Type} [Fintype B] [Fintype I] [Nonempty I] [DecidableEq B] [DecidableEq I]
    [Fintype Ω] [Nonempty Ω] {t K n : ℕ} {α δ : ℝ} {ξ : Ω → ℤ}

lemma sqMRoughRight (ht : sqMRoughAt t K α) (hs : SqMdSparse ξ δ)
    (hi : Fintype.card I ≤ t^K) (hd : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (hn : 0 < n) (hl : n ≤ t^K) (X : I → I → ℤ) :
    1/(40*(n:ℝ)) ≤ SqAnProb (fun w : I → B ⊕ I → Ω => SqTwRough n
      (Matrix.of (SqMdRows ξ X (fun i j => w i (.inr j)))).det.natAbs) := by
  let e : (I → B ⊕ I → Ω) ≃ ((I → B → Ω) × (I → I → Ω)) :=
    { toFun := fun w => (fun i j => w i (.inl j), fun i j => w i (.inr j))
      invFun := fun w i => Sum.elim (w.1 i) (w.2 i)
      left_inv := by intro w; ext i j; cases j <;> rfl
      right_inv := by intro w; rfl }
  let f (z : I → I → Ω) := SqAnInd (SqTwRough n (Matrix.of (SqMdRows ξ X z)).det.natAbs)
  refine (ht I Ω ξ δ hs hi hd n hn hl X).trans (le_of_eq ?_)
  change (𝔼 z, f z) = 𝔼 w, f (e w).2
  rw [Fintype.expect_equiv e _ (fun z => f z.2) (fun _ => rfl),SqMdExpectProd]
  simp only [Fintype.expect_const]

end




section
open Finset
open scoped Classical BigOperators

variable {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [DecidableEq A]
    {δ : ℝ} {ξ : Ω → ℤ} {b : ℕ}

noncomputable def sqMAtom (ξ : Ω → ℤ) (X : A → ℤ) (h : A → Fin b) :=
  SqAnProb (fun w => (b:ℤ) ∣ SqMdDot h (SqMdRow ξ X w))

noncomputable def sqMAtomKernel (ξ : Ω → ℤ) (h : A → Fin b) (s : Fin b) :=
  ∏ i, ‖𝔼 w, SqMdE (ξ w • (h i).val • SqMdGrid s)‖

lemma sqMAtomFourier (hb : 0 < b) (hs : SqMdSparse ξ δ) (X : A → ℤ) (h : A → Fin b) :
    (sqMAtom ξ X h : ℂ) = 𝔼 s : Fin b, SqMdE (SqMdDot h X • SqMdGrid s) *
      (sqMAtomKernel ξ h s : ℂ) := by
  have he (x : UnitAddCircle) :
      (𝔼 w, SqMdE (ξ w • x)) = (↑‖𝔼 w, SqMdE (ξ w • x)‖:ℂ) := by
    have hr := (abs_le.mp (Complex.abs_re_le_norm (SqMdE x))).1
    rw [SqMdE_norm] at hr
    have ha : 0 ≤ 1-δ+δ*(SqMdE x).re := by
      linarith [hs.2.1, mul_le_mul_of_nonneg_left hr hs.1]
    rw [SqMdSparse_char hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  change ((𝔼 w, SqMdInd ((b:ℤ) ∣ SqMdDot h (SqMdRow ξ X w)) : ℝ):ℂ) = _
  simp only [Complex.ofReal_expect,SqMdMod_expand hb]
  change (𝔼 w, 𝔼 s, SqMdE (SqMdDot h (SqMdRow ξ X w) • SqMdGrid (b:=b) s)) = _
  rw [expect_comm]
  apply expect_congr rfl
  intro s _
  rw [SqMdRow_char,sqMAtomKernel,Complex.ofReal_prod]
  exact congrArg (_ * ·) (prod_congr rfl (fun _ _ => he _))

lemma sqMAtomZero (hb : 0 < b) (hs : SqMdSparse ξ δ) (h : A → Fin b) :
    sqMAtom ξ 0 h = 𝔼 s, sqMAtomKernel ξ h s := by
  apply Complex.ofReal_injective
  rw [sqMAtomFourier hb hs,Complex.ofReal_expect]
  simp [SqMdDot,SqMdE_zero]

lemma sqMAtomMax (hb : 0 < b) (hs : SqMdSparse ξ δ) (X : A → ℤ) (h : A → Fin b) :
    sqMAtom ξ X h ≤ sqMAtom ξ 0 h := by
  have he := congrArg norm (sqMAtomFourier hb hs X h)
  have hn : 0 ≤ sqMAtom ξ X h := SqAnProb_nonneg _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at he
  rw [he,sqMAtomZero hb hs]
  refine (SqMdExpectNorm _).trans (expect_le_expect fun s _ => ?_)
  rw [norm_mul,SqMdE_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold sqMAtomKernel; positivity)]

lemma sqMAtomLower (hb : 0 < b) (hs : SqMdSparse ξ δ) (h : A → Fin b) :
    1/(b:ℝ) ≤ sqMAtom ξ 0 h := by
  rw [sqMAtomZero hb hs,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hz : sqMAtomKernel ξ h ⟨0,hb⟩ = 1 := by
    simp [sqMAtomKernel,SqMdGrid,SqMdE_zero]
  exact hz.ge.trans (single_le_sum (f:=sqMAtomKernel ξ h)
    (fun _ _ => by unfold sqMAtomKernel; positivity) (mem_univ _))

end




section
open Finset
open scoped BigOperators Classical

variable {Ω A J : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] {δ T U : ℝ} {ξ : Ω → ℤ} {b : ℕ}

noncomputable def sqMDefects (X : J → A → ℤ) (h : A → Fin b) :=
  ∑ j, SqAnInd (¬ (b:ℤ) ∣ SqMdDot h (X j))

lemma sqMKernelProduct (J : Type) [Fintype J] [DecidableEq J] (ξ : Ω → ℤ) (h : A → Fin b) :
    SqAnProb (fun w : J → A → Ω => SqMdKernel (SqMdRows ξ 0 w) h) =
      sqMAtom ξ 0 h ^ Fintype.card J := by
  let P (z : A → Ω) := (b:ℤ) ∣ SqMdDot h (SqMdRow ξ 0 z)
  have hh (w : J → A → Ω) :
      SqAnInd (SqMdKernel (SqMdRows ξ 0 w) h) = ∏ j, SqAnInd (P (w j)) := by
    change SqAnInd (∀ j, P (w j)) = _
    by_cases hw : ∀ j, P (w j)
    · rw [SqAnInd_true hw]
      exact (prod_eq_one (fun j _ => SqAnInd_true (hw j))).symm
    rw [SqAnInd_false hw]
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    exact (prod_eq_zero (mem_univ j) (SqAnInd_false hj)).symm
  unfold SqAnProb
  simp_rw [hh]
  rw [SqMdExpectPi (fun _ z => SqAnInd (P z)), prod_const, card_univ]
  rfl

lemma sqMDefectTilt (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → A → ℤ) (h : A → Fin b) (T : ℝ) :
    (𝔼 w, Real.exp (-T * sqMDefects (SqMdRows ξ X w) h)) ≤
      (sqMAtom ξ 0 h + Real.exp (-T)) ^ Fintype.card J := by
  let P (j : J) (z : A → Ω) := (b:ℤ) ∣ SqMdDot h (SqMdRow ξ (X j) z)
  let f (j : J) (z : A → Ω) := Real.exp (-T * SqAnInd (¬ P j z))
  have hh (w : J → A → Ω) : Real.exp (-T * sqMDefects (SqMdRows ξ X w) h) =
      ∏ j, f j (w j) := by
    rw [sqMDefects, mul_sum, Real.exp_sum]
    rfl
  simp_rw [hh]
  rw [SqMdExpectPi f, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  intro j _
  refine le_trans ?_ (add_le_add_left (sqMAtomMax hb hs (X j) h) _)
  change _ ≤ (𝔼 z, SqAnInd (P j z)) + Real.exp (-T)
  rw [← Fintype.expect_const (ι:=A → Ω) (Real.exp _), ← expect_add_distrib]
  apply expect_le_expect
  intro z _
  by_cases h' : P j z
  · simp [f,SqAnInd,h',(Real.exp_pos _).le]
  · simp [f,SqAnInd,h']

lemma sqMDefectProb (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → A → ℤ) (h : A → Fin b) (ht : 0 ≤ T)
    (hT : (b:ℝ) * Fintype.card J ≤ Real.exp T) (U : ℝ) :
    SqAnProb (fun w => sqMDefects (SqMdRows ξ X w) h ≤ U) ≤
      Real.exp (T*U+1) * SqAnProb
        (fun w : J → A → Ω => SqMdKernel (SqMdRows ξ 0 w) h) := by
  have he := SqAnProb_markov (fun w => sqMDefects (SqMdRows ξ X w) h ≤ U)
    (fun w => Real.exp (-T * sqMDefects (SqMdRows ξ X w) h))
    (fun _ => (Real.exp_pos _).le) (u := Real.exp (-T*U))
    (fun _ hw => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr ht)))
  let p := sqMAtom ξ 0 h
  have hp : 0 < p := lt_of_lt_of_le (by positivity) (sqMAtomLower hb hs h)
  let r := Real.exp (-T) / p
  have hr : Fintype.card J * r ≤ 1 := by
    rw [show r = _ from rfl, ← mul_div_assoc, div_le_iff₀ hp, one_mul]
    refine le_trans ?_ (sqMAtomLower hb hs h)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
        one_mul,mul_comm]
    exact hT
  rw [sqMKernelProduct]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-T * U))
  rw [← mul_assoc, ← Real.exp_add, show -T*U + (T*U+1) = 1 by ring]
  refine he.trans ((sqMDefectTilt hb hs X h T).trans ?_)
  have ha : p + Real.exp (-T) ≤ Real.exp r * p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) hp.le)
    rw [add_mul,show r = _ from rfl,div_mul_cancel₀ _ hp.ne',one_mul,add_comm]
  refine (pow_le_pow_left₀ (add_nonneg hp.le (Real.exp_pos _).le) ha _).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) (pow_nonneg hp.le _)
end
