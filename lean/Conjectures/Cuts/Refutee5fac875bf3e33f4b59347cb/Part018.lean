import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part017

section
open Filter Finset
open scoped BigOperators Classical

section

variable {R : ℕ} {D H c : ℝ} {J : Type*} [Fintype J]

structure SqMdReserve (R : ℕ) (D H c : ℝ) : Prop where
  grade : SqMdGradeCost R D H c
  loss : H*((R^1000:ℕ):ℝ)^(1/10:ℝ)*(R:ℝ)^895 ≤ 4*c*((R^1000:ℕ):ℝ)

theorem SqMdReserve_eventually (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, SqMdReserve R D H c := by
  filter_upwards [SqMdGradeCost_eventually hd hh hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (H/(4*c))]
    with R hg hr
  have hp : (1:ℝ) ≤ R := Nat.one_le_cast.mpr ((show 1 ≤ 1100 by decide).trans hg.large)
  have he : H ≤ R*(4*c) := (div_le_iff₀ (by positivity)).mp hr
  refine ⟨hg,?_⟩
  rw [SqMdThousand R (n:=100) (by norm_num), Nat.cast_pow, mul_assoc, ← pow_add]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_comm (R:ℝ), mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide)) (by positivity)

lemma SqMdReserve_loss {n : ℕ} (h : SqMdReserve R D H c)
    (hj : (Fintype.card J:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ))
    (ht : 40*c*((R^1000:ℕ):ℝ) ≤ n) : 10*(Fintype.card J * R^895) ≤ n := by
  have hh := (mul_le_mul_of_nonneg_right hj (pow_nonneg (Nat.cast_nonneg R) 895)).trans h.loss
  exact_mod_cast (show 10*((Fintype.card J:ℝ)*(R:ℝ)^895) ≤ n by linarith)

lemma SqMdReserve_mass {m n : ℕ} (ht : 40*c*((R^1000:ℕ):ℝ) ≤ n)
    (hc : 8*n ≤ 100*m) : 3*c*((R^1000:ℕ):ℝ) ≤ m := by
  have hh : 8*(n:ℝ) ≤ 100*m := by exact_mod_cast hc
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma SqMdReserve_retained {h m n t : ℕ} (hp : 0 < h) (hm : t ≤ m)
    (hn : 99*(m:ℝ)/100 ≤ h*n) : 40*(1/(50*(h:ℝ)))*t ≤ n := by
  have hp' : (0:ℝ) < h := by exact_mod_cast hp
  have hh : (t:ℝ) ≤ m := by exact_mod_cast hm
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) t]

end

section

variable {W : Type} {J Ω I A : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  {R i B : ℕ} {D : ℝ} {T : Finset W} {level : Ω → J} {a : J → ℕ}
  {L : J → Ω → ℤ} {s : W → Ω} {Y : J → W → ℕ} {w : Ω → I → SqMdDraw A B}

lemma SqMdTests_fibers
    (hl : SqMdAllLarge level L (fun _ a x => SqMdHit a (w x))
      (R^1000) (Fintype.card I) ((R^1000)^10000) D s)
    (hy : ∀ j ∈ SqMdLater T (level ∘ s) a i R,
      ∀ k ∈ SqMdFiber T (level ∘ s) j, L j (s k) = (Y j k:ℤ)) :
    ∀ j ∈ SqMdLater T (level ∘ s) a i R,
      SqMdRootTests (w ∘ s) (SqMdFiber T (level ∘ s) j) (Y j) R D := by
  intro j hj
  have hs : ((R^1000:ℕ):ℝ)^(895/1000:ℝ) ≤ (SqMdFiber T (level ∘ s) j).card := by
    rw [SqMdThousand R (n:=895) (by norm_num)]
    exact_mod_cast (SqMdLater_mem.mp hj).2
  have hh := hl j _ _ hs (fun k hk => (mem_filter.mp hk).2) (hy j hj)
  rw [SqMdThousand_cap] at hh
  exact hh

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W : Type} {J Ω I A : Type*} [Fintype I] [Fintype A] [Fintype J] [DecidableEq J]
  {R i B u p : ℕ} {D H c : ℝ} {T : Finset W} {level : Ω → J} {a : J → ℕ}
  {L : J → Ω → ℤ} {s : W → Ω} {Y : J → W → ℕ} {w : Ω → I → SqMdDraw A B}
  {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {d : J → J → ℕ} {j₀ : J}

structure SqMdChosen (P : SqTrLaw) (g ζ : P.ι → UnitAddCircle) (R i : ℕ)
    (level : Ω → J) (a : J → ℕ) (s : W → Ω) (T : Finset W)
    (L : J → Ω → ℤ) (d : J → J → ℕ) (Y : J → W → ℕ)
    (j₀ : J) (G : Finset UnitAddCircle) (y : ℕ) : Prop where
  first : j₀ ∈ SqMdLater T (level ∘ s) a i R
  minimal : ∀ j ∈ SqMdLater T (level ∘ s) a i R, a j₀ ≤ a j
  actual : SqMdActual P g ζ R (SqMdLater T (level ∘ s) a i R) (d j₀)
    (SqMdFiber T (level ∘ s)) Y G y
  frequent : SqMdFrequent
    (SqMdMask level L d j₀ (SqMdLater T (level ∘ s) a i R) G.card y) s T

theorem SqMdChosen_exists
    (hc : SqMdReserve R D H c)
    (hg : SqMdGrade P g ψ (R^1000) (Fintype.card I) B (R^998))
    (hlevels : (Fintype.card J:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ))
    (ht : 40*c*((R^1000:ℕ):ℝ) ≤ T.card)
    (hsize : 1000*u ≤ T.card) (hcut : sqMCumul T (a ∘ (level ∘ s)) i ≤ 801*u)
    (h₀ : j₀ ∈ SqMdLater T (level ∘ s) a i R)
    (hmin : ∀ j ∈ SqMdLater T (level ∘ s) a i R, a j₀ ≤ a j)
    (hd₀ : d j₀ j₀ = 1)
    (hp : 0 < p) (hmax : p ≤ sqMMaxDet R)
    (hden : SqCgDenoms (fun x : P.good => ζ x.val) R p)
    (hl : SqMdAllLarge level L (fun _ v x => SqMdHit v (w x))
      (R^1000) (Fintype.card I) ((R^1000)^10000) D s)
    (hy : ∀ j ∈ SqMdLater T (level ∘ s) a i R,
      ∀ k ∈ SqMdFiber T (level ∘ s) j, L j (s k) = (Y j k:ℤ))
    (ha : SqMdApprox P g (fun x k => Y (level (s k)) k • (d j₀ (level (s k)) • ζ x))
      ψ (w ∘ s) (SqMdKeep T (level ∘ s) a i R) (SqMdAnglePrice (R^1000))) :
    ∃ G y, SqMdChosen P g ζ R i level a s T L d Y j₀ G y := by
  let Z := SqMdLater T (level ∘ s) a i R
  let U := SqMdFiber T (level ∘ s)
  have hz : (Z.card:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ) :=
    (Nat.cast_le.mpr (card_le_univ Z)).trans hlevels
  have hh := SqMdKeep_size hcut hsize (SqMdReserve_loss hc hlevels ht)
  have hj : ∀ j ∈ Z, ∀ k ∈ U j, (level ∘ s) k = j :=
    fun _ _ _ hk => (mem_filter.mp hk).2
  obtain ⟨G,y,hg'⟩ := SqMdActual_exists (level:=level ∘ s) hc.grade hg h₀ hd₀ hp hmax hden
    (fun j h => (SqMdLater_mem.mp h).2) (SqMdTests_fibers hl hy)
    (fun j h => SqMdKeep_fiber h) hj hz (SqMdReserve_mass ht hh) ha
  exact ⟨G,y,h₀,hmin,hg',SqMdFrequent_of_classes U Y
    (fun _ _ => filter_subset _ _) hj hy hh hg'.few⟩

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {R l n z o : ℕ} {D m : ℝ}

set_option maxRecDepth 16384 in
lemma SqMdMany_count (hr : 0 < R) (hn : (n:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2)
    (hm : ((R^1000:ℕ):ℝ) ≤ m) (hl : R^100 ≤ 2*l) (ho : R^915 ≤ o)
    (hf : m*l*o < 100*n*(z:ℝ)) :
    (R:ℝ)^15 < 200*D*z := by
  have h₁ : (R:ℝ)^100 ≤ 2*l := by exact_mod_cast hl
  have h₂ : (R:ℝ)^915 ≤ o := by exact_mod_cast ho
  rw [Nat.cast_pow] at hm hn
  have hm' : 0 < m := (pow_pos (Nat.cast_pos.mpr hr) _).trans_le hm
  have h₃ : (R:ℝ)^1000 * (R:ℝ)^100 * (R:ℝ)^915 ≤ m*(2*l)*o := by
    gcongr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ ((R:ℝ)^1000)^2 by positivity)
  have he : ((R:ℝ)^1000)^2*(R:ℝ)^15 = (R:ℝ)^1000*(R:ℝ)^100*(R:ℝ)^915 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) z)]

lemma SqMdMany_two (hr : 0 < R) (hd : 200*D ≤ R)
    (hz : (R:ℝ)^15 < 200*D*z) : 2 ≤ z := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h₁ : (R:ℝ) ≤ (R:ℝ)^15 := le_self_pow₀ hR (by decide)
  by_contra! h
  have h₂ : (z:ℝ) ≤ 1 := by exact_mod_cast (show z ≤ 1 by omega)
  exact hz.not_ge ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans h₁))

end

section

variable {W : Type} {J Ω E : Type*} [Fintype W] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] {R i B C y : ℕ} {D m A U : ℝ}
  {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle} {V : Ω → E}

variable (h : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
  (hb : SqMdRetained level L d V C B A m U s T)
  (hr : 0 < R) (hc : R^1006 ≤ C)
  (hn : (Fintype.card W:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2)
  (hm : ((R^1000:ℕ):ℝ) ≤ m) (hl : R^100 ≤ 2*Fintype.card J)
include h hb hr hc hn hm hl

theorem SqMdChosen_many :
    (R:ℝ)^15 < 200*D*(SqMdLater T (level ∘ s) a i R).card := by
  have : Nonempty J := ⟨j₀⟩
  have hp := h.actual.cap.trans hc
  exact SqMdMany_count hr hn hm hl h.actual.order.le
    (SqMdRetained_order hb h.frequent (SqCgPos h.actual.group) hp
      (h.actual.residue.le.trans hp))

theorem SqMdChosen_two (hd : 200*D ≤ R) :
    2 ≤ (SqMdLater T (level ∘ s) a i R).card :=
  SqMdMany_two hr hd (SqMdChosen_many h hb hr hc hn hm hl)

theorem SqMdChosen_next (hd : 200*D ≤ R) (ha : Function.Injective a) :
    ∃ j ∈ SqMdLater T (level ∘ s) a i R, a j₀ < a j := by
  have hh := SqMdChosen_two h hb hr hc hn hm hl hd
  by_contra! hle
  have hs : SqMdLater T (level ∘ s) a i R ⊆ {j₀} := by
    intro j hj
    exact mem_singleton.mpr (ha ((hle j hj).antisymm (h.minimal j hj)))
  have ht := card_le_card hs
  rw [card_singleton] at ht
  exact (by decide : ¬2 ≤ 1) (hh.trans ht)

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {B H p i j k : ℕ}

def SqMdStepsRatio (B H i j : ℕ) := sqMSteps B H j / sqMSteps B H i

lemma SqMdStepsRatio_refl (B H i : ℕ) : SqMdStepsRatio B H i i = 1 :=
  Nat.div_self (sqMSteps_pos B H i)

lemma SqMdStepsRatio_mul (B H : ℕ) (h : i ≤ j) :
    sqMSteps B H i * SqMdStepsRatio B H i j = sqMSteps B H j :=
  Nat.mul_div_cancel' (sqMSteps_dvd B H h)

lemma SqMdStepsRatio_trans (B H : ℕ) (hi : i ≤ j) (hj : j ≤ k) :
    SqMdStepsRatio B H i k = SqMdStepsRatio B H i j * SqMdStepsRatio B H j k := by
  apply Nat.eq_of_mul_eq_mul_left (sqMSteps_pos B H i)
  rw [SqMdStepsRatio_mul B H (hi.trans hj), ← Nat.mul_assoc,
    SqMdStepsRatio_mul B H hi,SqMdStepsRatio_mul B H hj]

lemma SqMdStepsRatio_hit (hB : 0 < B) (hp : 0 < p) (hH : p ≤ H)
    (hj : i + sqMPeriod B p ≤ j) : p ∣ SqMdStepsRatio B H i j := by
  obtain ⟨k,hk,hk',hd⟩ := sqMJump_hits hB hp hH i
  apply (Nat.dvd_div_iff_mul_dvd (sqMSteps_dvd B H ((Nat.le_add_right _ _).trans hj))).mpr
  refine dvd_trans ?_ (sqMSteps_dvd B H (Nat.succ_le_of_lt (hk'.trans_le hj)))
  rw [sqMSteps_succ]
  exact Nat.mul_dvd_mul (sqMSteps_dvd _ _ hk) hd

lemma SqMdPeriod_cost (hB : 0 < B) (hp : B ≤ p) : sqMPeriod B p * B ≤ 2*p := by
  rw [sqMPeriod,Nat.succ_mul]
  have hh := Nat.div_mul_le_self (p-1) B
  omega

end

section

variable {W : Type} {J Ω : Type*} [Fintype J] [DecidableEq J]
  {R i B H y p : ℕ} {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle}

variable (h : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
include h

lemma SqMdChosen_attained (hR : 0 < R) {j : J}
    (hj : j ∈ SqMdLater T (level ∘ s) a i R) :
    ∃ k ∈ SqMdFiber T (level ∘ s) j, d j₀ j * Y j k ≡ y [MOD G.card] := by
  have hh := h.actual.few j hj
  have hp := (pow_pos hR _).trans_le (SqMdLater_mem.mp hj).2
  exact SqCgFail_witness le_rfl (by omega)

lemma SqMdChosen_unit (hR : 0 < R) (hp : p ∣ G.card) (hy : ¬ p ∣ y) {j : J}
    (hj : j ∈ SqMdLater T (level ∘ s) a i R) : ¬ p ∣ d j₀ j := by
  obtain ⟨k,_,he⟩ := SqMdChosen_attained h hR hj
  exact fun hd => hy ((he.dvd_iff hp).mp (dvd_mul_of_dvd_left hd _))

theorem SqMdChosen_window (hR : 0 < R) (hp : p ∣ G.card) (hy : ¬ p ∣ y)
    (ha : Function.Injective a) (hB : 0 < B) (hH : p ≤ H)
    (hd : ∀ j, a j₀ ≤ a j → d j₀ j = SqMdStepsRatio B H (a j₀) (a j)) :
    (SqMdLater T (level ∘ s) a i R).card ≤ sqMPeriod B p := by
  have hp' := Nat.pos_of_dvd_of_pos hp (SqCgPos h.actual.group)
  have he : (Ico (a j₀) (a j₀ + sqMPeriod B p)).card = sqMPeriod B p := by
    rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  refine le_trans (card_le_card_of_injOn a ?_ ha.injOn) he.le
  intro j hj
  refine mem_Ico.mpr ⟨h.minimal j hj,?_⟩
  apply lt_of_not_ge
  intro hle
  apply SqMdChosen_unit h hR hp hy hj
  rw [hd j (h.minimal j hj)]
  exact SqMdStepsRatio_hit hB hp' hH hle

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {t R B l z p : ℕ} {α : ℝ}

lemma SqMdSpan_bound (ht : 0 < t) (hB : (t:ℝ)^(9/10-α/2000:ℝ) ≤ B)
    (hl : (t:ℝ)^(1/10:ℝ) ≤ 2*l) (hp : B ≤ p) (hz : z ≤ sqMPeriod B p) :
    z*(t:ℝ)^(1-(α/1000)/2) ≤ 4*l*p := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hB' : 0 < B := Nat.cast_pos.mp ((Real.rpow_pos_of_pos ht' _).trans_le hB)
  have he : (t:ℝ)^(1-(α/1000)/2) = (t:ℝ)^(9/10-α/2000:ℝ)*(t:ℝ)^(1/10:ℝ) := by
    rw [← Real.rpow_add ht']
    congr 1
    ring
  have hc : (z:ℝ)*B ≤ 2*p := by
    exact_mod_cast (Nat.mul_le_mul_right _ hz).trans (SqMdPeriod_cost hB' hp)
  rw [he, ← mul_assoc]
  refine (mul_le_mul ((mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)).trans hc)
    hl (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma SqMdSpan_power (hr : 0 < R) (hα : α ≤ 1)
    (hB : ((R^1000:ℕ):ℝ)^(9/10-α/2000:ℝ) ≤ B) :
    R^1006 ≤ B^2 := by
  have ht : (1:ℝ) ≤ ((R^1000:ℕ):ℝ) := Nat.one_le_cast.mpr (pow_pos hr _)
  have he : (R:ℝ)^1006 ≤ (B:ℝ)^2 := by
    rw [← SqMdThousand R (z:=1006/1000) (n:=1006) (by norm_num)]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hB 2)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le ht
    norm_num
    linarith
  exact_mod_cast he

lemma SqMdSpan_levels (hl : R^100 ≤ 2*l) :
    ((R^1000:ℕ):ℝ)^(1/10:ℝ) ≤ 2*l := by
  rw [SqMdThousand R (n:=100) (by norm_num)]
  exact_mod_cast hl

end

section

variable {W : Type} {J Ω : Type*} [Fintype J] [DecidableEq J]
  {R i B H y p : ℕ} {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle} {α : ℝ}

theorem SqMdChosen_span (h : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
    (hR : 0 < R) (hp : p ∣ G.card) (hy : ¬ p ∣ y) (ha : Function.Injective a)
    (hB : ((R^1000:ℕ):ℝ)^(9/10-α/2000:ℝ) ≤ B)
    (hl : R^100 ≤ 2*Fintype.card J) (hp' : B ≤ p) (hH : p ≤ H)
    (hd : ∀ j, a j₀ ≤ a j → d j₀ j = SqMdStepsRatio B H (a j₀) (a j)) :
    (SqMdLater T (level ∘ s) a i R).card * ((R^1000:ℕ):ℝ)^(1-(α/1000)/2) ≤
      4*Fintype.card J*p := by
  have ht := pow_pos hR 1000
  have hB' : 0 < B :=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _).trans_le hB)
  exact SqMdSpan_bound ht hB (SqMdSpan_levels hl) hp'
    (SqMdChosen_window h hR hp hy ha hB' hH hd)

end
end


section
open Finset
open scoped BigOperators Classical

variable {B H M j l p k P o d : ℕ}

lemma sqMJump_factor (hp : 0 < p) (h : p ≤ B) :
    p ∣ ∏ r ∈ range B, (r+1) := by
  have he : p-1 ∈ range B := mem_range.mpr (by omega)
  exact dvd_trans (show p ∣ p-1+1 by rw [show p-1+1 = p by omega]) (dvd_prod_of_mem (fun r => r+1) he)

lemma sqMJump_power (hp : 0 < p) (h : p ≤ B) (hk : p^k ≤ B^2) (H j : ℕ) :
    p^k ∣ sqMJump B H j := by
  have ht : (p^(k/2))^2 ≤ B^2 := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp (by omega : k / 2 * 2 ≤ k)).trans hk
  have ht' : p^(k/2) ≤ B := by nlinarith
  have hh := sqMJump_factor (pow_pos hp (k/2)) ht'
  have hr := sqMJump_factor hp h
  refine dvd_mul_of_dvd_left ?_ _
  rw [pow_succ _ 2]
  refine dvd_trans (pow_dvd_pow p (by omega : k ≤ k/2*2+1)) ?_
  rw [pow_succ,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hh _) hr

lemma sqMSteps_jump (B H : ℕ) (hj : j < l) :
    sqMJump B H j ∣ sqMSteps B H l / sqMSteps B H j := by
  apply (Nat.dvd_div_iff_mul_dvd (sqMSteps_dvd B H hj.le)).mpr
  rw [←sqMSteps_succ]
  exact sqMSteps_dvd B H hj

lemma sqMSteps_interval (B H : ℕ) {i : ℕ} (hj : j ≤ i) (hi : i < l) :
    sqMJump B H i ∣ sqMSteps B H l / sqMSteps B H j := by
  apply (Nat.dvd_div_iff_mul_dvd (sqMSteps_dvd B H (hj.trans hi.le))).mpr
  refine dvd_trans (mul_dvd_mul_right (sqMSteps_dvd B H hj) _) ?_
  rw [←sqMSteps_succ]
  exact sqMSteps_dvd B H hi

lemma sqMJump_remove (hP : 0 < P) (hB : P ≤ B^2) (hd : sqMJump B H j ∣ d)
    (ho : o ∣ SqCgOrder P d) (hp : Nat.Prime p) (h : p ∣ o) : B < p := by
  by_contra! hsmall
  have he : p^(P.factorization p) ∣ d :=
    dvd_trans (sqMJump_power hp.pos hsmall ((Nat.le_of_dvd hP
      (Nat.ordProj_dvd P p)).trans hB) H j) hd
  refine Nat.not_dvd_ordCompl hp hP.ne'
    (dvd_trans h (dvd_trans ho ((SqCgOrder_dvd_iff hP).mpr ?_)))
  rw [mul_comm]
  exact dvd_trans (Nat.ordProj_mul_ordCompl_eq_self P p).symm.dvd (mul_dvd_mul_right he _)

lemma sqMJump_cofactor (hB : P ≤ B^2) (hp : B < p) : P / p ≤ B := by
  have h : P ≤ B*p := hB.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ hp.le)
  exact (Nat.div_le_div_right h).trans (by rw [Nat.mul_div_cancel _ (by omega : 0 < p)])

theorem sqMJump_isolate (hP : 0 < P) (hB : P ≤ B^2) (hd : sqMJump B H j ∣ d)
    (ho : o ∣ SqCgOrder P d) (ho' : 1 < o) :
    Nat.Prime o ∧ B < o ∧ o ∣ P ∧ P/o ≤ B ∧ P/o ∣ d := by
  have hopen := dvd_trans ho (SqCgOrder_dvd hP)
  have hc : o ≤ B^2 := (Nat.le_of_dvd hP hopen).trans hB
  have hpr : Nat.Prime o := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd ho'.ne'
    have hpb := sqMJump_remove hP hB hd ho hp h
    have hc' := sqMJump_cofactor hc hpb
    have he : o / p = 1 := by
      by_contra hh
      obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hh
      have hqb := sqMJump_remove hP hB hd ho hq (dvd_trans hq' (Nat.div_dvd_of_dvd h))
      exact hqb.not_ge ((Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) h)
        hp.pos) hq').trans hc')
    rwa [Nat.eq_of_dvd_of_div_eq_one h he] at hp
  have hl := sqMJump_remove hP hB hd ho hpr dvd_rfl
  have hc' := sqMJump_cofactor hB hl
  have hpos := Nat.div_pos (Nat.le_of_dvd hP hopen) hpr.pos
  exact ⟨hpr,hl,hopen,hc',dvd_trans (by simpa using
    (sqMJump_power hpos hc' (k:=1) (by rw [pow_one]; nlinarith) H j)) hd⟩

end




section
open Finset
open scoped BigOperators Classical

section

variable {m p B H i n y : ℕ}

lemma SqMdCofactor_nonzero (hm : 0 < m) (hp : p = SqCgOrder m y)
    (hs : m / p < p) : ¬ p ∣ y := by
  have hd : p ∣ m := hp ▸ SqCgOrder_dvd hm
  intro hy
  have hh : m ∣ m/p * y := (Nat.div_mul_cancel hd).symm.dvd.trans
    (Nat.mul_dvd_mul dvd_rfl hy)
  have hc : SqCgOrder m y ∣ m/p := (SqCgOrder_dvd_iff hm).mpr hh
  rw [← hp] at hc
  exact hs.not_ge (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hd)
    (hp ▸ SqCgOrder_pos hm)) hc)

structure SqMdIsolated (m y p B H i : ℕ) : Prop where
  order : p = SqCgOrder m y
  prime : p.Prime
  large : B < p
  modulus : p ∣ m
  residue : ¬ p ∣ y
  small : m/p ≤ B
  jump : m/p ∣ sqMJump B H i

lemma SqMdIsolated_step (h : SqMdIsolated m y p B H i) (hn : i < n) :
    m/p ∣ SqMdStepsRatio B H i n := h.jump.trans (sqMSteps_jump B H hn)

lemma SqMdIsolated_coprime (h : SqMdIsolated m y p B H i) (hm : 0 < m) :
    p.Coprime (m / p) := by
  have hpos := Nat.div_pos (Nat.le_of_dvd hm h.modulus) h.prime.pos
  exact h.prime.coprime_iff_not_dvd.mpr fun hd =>
    (h.small.trans_lt h.large).not_ge (Nat.le_of_dvd hpos hd)

end

section

variable {W : Type} {J Ω E : Type*} [Fintype W] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E] {R i B H y b C : ℕ} {D m A U α : ℝ}
  {T : Finset W} {level : Ω → J} {a : J → ℕ} {L : J → Ω → ℤ}
  {s : W → Ω} {Y : J → W → ℕ} {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle}
  {d : J → J → ℕ} {j₀ : J} {G : Finset UnitAddCircle} {V : Ω → E}

theorem SqMdChosen_isolate (h : SqMdChosen P g ζ R i level a s T L d Y j₀ G y)
    (hb : SqMdRetained level L d V C b A m U s T)
    (hr : 0 < R) (hc : R^1006 ≤ C)
    (hn : (Fintype.card W:ℝ) ≤ D*((R^1000:ℕ):ℝ)^2)
    (hm : ((R^1000:ℕ):ℝ) ≤ m) (hl : R^100 ≤ 2*Fintype.card J)
    (hd : 200*D ≤ R) (ha : Function.Injective a)
    (hα : α ≤ 1) (hB : ((R^1000:ℕ):ℝ)^(9/10-α/2000:ℝ) ≤ B)
    (hstep : ∀ j, a j₀ ≤ a j → d j₀ j = SqMdStepsRatio B H (a j₀) (a j)) :
    SqMdIsolated G.card y (SqCgOrder G.card y) B H (a j₀) := by
  obtain ⟨j,hj,hj'⟩ := SqMdChosen_next h hb hr hc hn hm hl hd ha
  have hp := SqCgPos h.actual.group
  have hcap := h.actual.cap.trans (SqMdSpan_power hr hα hB)
  have ho := h.actual.dvd j hj
  rw [SqCgDilate_card h.actual.group, hstep j hj'.le] at ho
  have h₁ : 1 < SqCgOrder G.card y := (Nat.one_le_pow _ _ hr).trans_lt h.actual.order
  obtain ⟨hprime,hlarge,hmod,hco,_⟩ :=
    sqMJump_isolate hp hcap (sqMSteps_jump B H hj') ho h₁
  refine ⟨rfl,hprime,hlarge,hmod,SqMdCofactor_nonzero hp rfl
    (hco.trans_lt hlarge),hco,?_⟩
  have hpos := Nat.div_pos (Nat.le_of_dvd hp hmod) hprime.pos
  have hh := sqMJump_factor hpos hco
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0) |>.trans
    (pow_dvd_pow_of_dvd hh _)) _

end
end




section
open Finset
open scoped BigOperators Classical

variable {A E : Type} {T : SqAnTower} {G j k q B i l P y p : ℕ}

def sqMNormalized (T : SqAnTower) (G j k i : ℕ) (σ : E → ℤ)
    (w : T.Sample E q B k) : ℤ :=
  ((G^(k-j):ℕ):ℤ)*T.ratio i (T.index k w.2)*T.localLabel k (sqMLayerMod T G k) σ w.2 w

lemma sqMPhysical_normalized (G : ℕ) (hj : j ≤ k) (σ : E → ℤ) (w : T.Sample E q B k)
    (hi : i ≤ T.index k w.2) :
    ((G^j:ℕ):ℤ)*T.Q i*sqMNormalized T G j k i σ w = sqMPhysical T G k σ w := by
  have he : G^j*G^(k-j) = G^k := by rw [←pow_add,Nat.add_sub_of_le hj]
  unfold sqMPhysical sqMNormalized SqAnTower.localStep
  rw [← he,← T.ratio_mul hi,Nat.cast_mul,Nat.cast_mul]
  ring

lemma sqMNormalized_local (T : SqAnTower) (G j i : ℕ) (σ : E → ℤ)
    (w : T.Sample E q B j) :
    sqMNormalized T G j j i σ w =
      T.ratio i (T.index j w.2) * T.localLabel j (sqMLayerMod T G j) σ w.2 w := by
  simp [sqMNormalized]

lemma sqMNormalized_change (G j : ℕ) (σ : E → ℤ)
    (w : T.Sample E q B k) (hi : i ≤ l) (hl : l ≤ T.index k w.2) :
    sqMNormalized T G j k i σ w =
      T.ratio i l * sqMNormalized T G j k l σ w := by
  rw [sqMNormalized,sqMNormalized,T.ratio_chain hi hl,Nat.cast_mul]
  ring

lemma sqMNormalized_pos (hG : 0 < G) (hk : k < T.J) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (σ : E → ℤ) (w : T.Sample E q B k)
    (hi : i ≤ T.index k w.2) (j : ℕ) :
    0 < sqMNormalized T G j k i σ w := by
  have hl := T.localLabel_pos hk (sqMLayerMod_pos hG T k) ht hF hq hB σ w.2 w
  have hr := T.ratio_pos hi
  unfold sqMNormalized
  positivity

lemma sqMNormalized_dvd (hj : j < k) (hi : i < T.endLevel j) (σ : E → ℤ)
    (w : T.Sample E q B k) (hiso : SqMdIsolated P y p T.base T.cut i) (hp : p ∣ G) :
    (P:ℤ) ∣ sqMNormalized T G j k i σ w := by
  have hk : i < T.index k w.2 := hi.trans_le (T.before hj w.2.val)
  have he : p ∣ G^(k-j) := dvd_trans hp (dvd_pow_self _ (by omega))
  have hr : P/p ∣ T.ratio i (T.index k w.2) := SqMdIsolated_step hiso hk
  apply dvd_mul_of_dvd_left
  have hd : P ∣ G^(k-j)*T.ratio i (T.index k w.2) :=
    dvd_trans (Nat.mul_div_cancel' hiso.modulus).symm.dvd (Nat.mul_dvd_mul he hr)
  exact_mod_cast hd

lemma sqMLayerMod_chain (G : ℕ) (hj : j ≤ k) (hk : k ≤ T.J) :
    sqMLayerMod T G j = G^(k-j)*sqMLayerMod T G k := by
  rw [sqMLayerMod,sqMLayerMod,←pow_add,show k-j+(T.J-k) = T.J-j by omega]

end





section
open Matrix

section
variable {ι J K : Type*}

def SqTwLeft (K : Type*) {ι : Type*} : ι ↪ ι ⊕ K := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

noncomputable def SqTwPush (e : ι ↪ J) (x : ι → ℤ) : J → ℤ := Function.extend e x 0

theorem SqTwPush_at (e : ι ↪ J) (x : ι → ℤ) (i : ι) :
    SqTwPush e x (e i) = x i := e.injective.extend_apply x 0 i

theorem SqTwPush_off (e : ι ↪ J) (x : ι → ℤ) (j : J) (hj : j ∉ Set.range e) :
    SqTwPush e x j = 0 := Function.extend_apply' _ _ _ hj

theorem SqTwPush_id (x : ι → ℤ) :
    SqTwPush (Function.Embedding.refl ι) x = x :=
  funext fun i => SqTwPush_at _ _ i

theorem SqTwPush_comp (e : ι ↪ J) (f : J ↪ K) (x : ι → ℤ) :
    SqTwPush (e.trans f) x = SqTwPush f (SqTwPush e x) := by
  funext k
  by_cases hk : k ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hk
    rw [SqTwPush_at]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact (SqTwPush_at (e.trans f) x i).trans (SqTwPush_at e x i).symm
    rw [SqTwPush_off e _ _ hj, SqTwPush_off]
    exact fun ⟨i,hi⟩ => hj ⟨i,f.injective hi⟩
  rw [SqTwPush_off f _ _ hk, SqTwPush_off]
  exact fun ⟨i,hi⟩ => hk ⟨e i,hi⟩

theorem SqTwPush_left (K : Type*) (x : ι → ℤ) :
    SqTwPush (SqTwLeft K) x = SqTwPut K x := by
  funext j
  cases j with
  | inl i => exact SqTwPush_at (SqTwLeft K) x i
  | inr k => exact SqTwPush_off (SqTwLeft K) x _ (by simp [Set.mem_range, SqTwLeft])

theorem SqTwPush_equiv (e : ι ≃ J) (x : ι → ℤ) :
    SqTwPush e.toEmbedding x = x ∘ e.symm := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (SqTwPush_at e.toEmbedding x i).trans (by simp)

theorem SqTwPush_single [DecidableEq ι] [DecidableEq J] (e : ι ↪ J) (i : ι) (a : ℤ) :
    SqTwPush e (Pi.single i a) = Pi.single (e i) a := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    rw [SqTwPush_at, Pi.single_apply, Pi.single_apply]
    simp
  rw [SqTwPush_off _ _ _ hj, Pi.single_eq_of_ne]
  exact fun he => hj ⟨i, he.symm⟩

noncomputable def SqTwPushMap (e : ι ↪ J) : (ι → ℤ) →ₗ[ℤ] (J → ℤ) where
  toFun := SqTwPush e
  map_add' x y := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [SqTwPush_at, Pi.add_apply]
    simp only [Pi.add_apply, SqTwPush_off e _ _ hj, add_zero]
  map_smul' c x := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [SqTwPush_at, Pi.smul_apply, RingHom.id_apply]
    simp only [Pi.smul_apply, SqTwPush_off e _ _ hj, smul_zero]

variable [Fintype ι] [Fintype J]

theorem SqTwPush_dot (e : ι ↪ J) (x : ι → ℤ) (v : J → ℤ) :
    SqTwPush e x ⬝ᵥ v = x ⬝ᵥ (v ∘ e) := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [SqTwPush_off _ _ _ hj, zero_mul])
    (fun i => by rw [SqTwPush_at, Function.comp_apply])

theorem SqTwPush_length (e : ι ↪ J) (x : ι → ℤ) :
    ∑ i, (SqTwPush e x i).natAbs = ∑ i, (x i).natAbs := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [SqTwPush_off _ _ _ hj]; rfl)
    (fun i => by rw [SqTwPush_at])

theorem SqTwPush_sq (e : ι ↪ J) (x : ι → ℤ) :
    ∑ i, (SqTwPush e x i : ℝ)^2 = ∑ i, (x i : ℝ)^2 := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [SqTwPush_off _ _ _ hj]; norm_num)
    (fun i => by rw [SqTwPush_at])



structure SqTwExtension (c : ℕ) (A : Matrix ι ι ℤ) (u : ι → ℤ)
    (D : Matrix J J ℤ) (v : J → ℤ) (e : ι ↪ J) : Prop where
  code : ∀ i, v (e i) = (c:ℤ) * u i
  rows : ∀ i, D (e i) = SqTwPush e (A i)
  reflect : ∀ x, SqTwPush e x ∈ SqTwRows D ↔ x ∈ SqTwRows A

variable {A : Matrix ι ι ℤ} {D : Matrix J J ℤ} {u : ι → ℤ} {v : J → ℤ}
  {c d : ℕ} {e : ι ↪ J}

theorem SqTwExtension_id (A : Matrix ι ι ℤ) (u : ι → ℤ) :
    SqTwExtension 1 A u A u (Function.Embedding.refl ι) := by
  exact ⟨fun i => by simp, fun i => (SqTwPush_id _).symm, fun x => by rw [SqTwPush_id]⟩

theorem SqTwExtension_mul [Fintype K] {F : Matrix K K ℤ} {w : K → ℤ} {f : J ↪ K}
    (h : SqTwExtension c A u D v e) (g : SqTwExtension d D v F w f) :
    SqTwExtension (d*c) A u F w (e.trans f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun x => ?_⟩
  · change w (f (e i)) = _
    rw [g.code, h.code, Nat.cast_mul, mul_assoc]
  · change F (f (e i)) = _
    rw [g.rows, h.rows, SqTwPush_comp]
  · rw [SqTwPush_comp, g.reflect, h.reflect]

theorem SqTwExtension_dot (h : SqTwExtension c A u D v e) (x : ι → ℤ) :
    SqTwPush e x ⬝ᵥ v = (c:ℤ) * (x ⬝ᵥ u) := by
  rw [SqTwPush_dot, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply, h.code, mul_left_comm]

theorem SqTwExtension_adjoin [DecidableEq J] (B : Matrix J ι ℤ) (hD : D.det ≠ 0)
    (v : ι ⊕ J → ℤ) (hv : ∀ i, v (.inl i) = (c:ℤ) * u i) :
    SqTwExtension c A u (SqTwAdjoin A B D) v (SqTwLeft J) := by
  refine ⟨hv, fun i => ?_, fun x => ?_⟩
  · rw [SqTwPush_left]
    exact SqTwAdjoin_row A B D i
  · rw [SqTwPush_left]
    exact SqTwAdjoin_reflect A B D hD

noncomputable def SqTwExtensionMap (h : SqTwExtension c A u D v e) :
    SqTwQuot A →ₗ[ℤ] SqTwQuot D :=
  (SqTwRows A).mapQ (SqTwRows D) (SqTwPushMap e) (fun x hx => (h.reflect x).mpr hx)

theorem SqTwExtensionMap_mk (h : SqTwExtension c A u D v e) (x : ι → ℤ) :
    SqTwExtensionMap h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (SqTwPush e x) := rfl

theorem SqTwExtensionMap_injective (h : SqTwExtension c A u D v e) :
    Function.Injective (SqTwExtensionMap h) := by
  intro x y he
  rw [← sub_eq_zero, ← map_sub] at he
  rw [← sub_eq_zero]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (SqTwRows A) (x - y)
  rw [← hz, SqTwExtensionMap_mk, Submodule.Quotient.mk_eq_zero, h.reflect] at he
  rwa [← hz, Submodule.Quotient.mk_eq_zero]

end
end




section
open Finset
open scoped BigOperators Classical

variable {A E : Type} {T : SqAnTower} {G j k q B i l : ℕ}

def sqMLiftDigit (T : SqAnTower) (k i : ℕ) (w : T.Sample E q B k) : ℕ :=
  T.ratio i (T.index k w.2)*(T.start (T.index k w.2)+(w.1.2 w.2).val)

def sqMLiftWord (e : E → A) (w : Fin q → SqMdDraw E B) : Fin q → SqMdDraw A B :=
  fun i => (e (w i).1,(w i).2)

lemma sqMLiftDigit_mul (w : T.Sample E q B k) (hk : k < T.J) (hi : i ≤ T.index k w.2) :
    T.Q i * sqMLiftDigit T k i w = T.R (T.index k w.2)+T.localStep k w.2*(w.1.2 w.2).val := by
  rw [sqMLiftDigit,←mul_assoc,T.ratio_mul hi,mul_add,
    SqAnTower.start_mul (SqAnTower.index_valid hk w.2).le]

lemma sqMLiftDigit_change (w : T.Sample E q B k) (hi : i ≤ l) (hl : l ≤ T.index k w.2) :
    sqMLiftDigit T k i w = T.ratio i l * sqMLiftDigit T k l w := by
  rw [sqMLiftDigit,sqMLiftDigit,T.ratio_chain hi hl,mul_assoc]

variable {e : E → A} {ρ : A → ℤ} {σ : E → ℤ}

lemma sqMLiftRep (hG : 0 < G) (hj : j ≤ k) (hk : k ≤ T.J)
    (he : ∀ a, ρ (e a) = ((G^(k-j):ℕ):ℤ)*σ a) (a : E) :
    SqMdRep ρ (sqMLayerMod T G j) (e a) =
      ((G^(k-j):ℕ):ℤ)*SqMdRep σ (sqMLayerMod T G k) a := by
  rw [SqMdRep,SqMdRep,he,sqMLayerMod_chain G hj hk,Nat.cast_mul]
  exact Int.mul_emod_mul_of_pos _ _ (by positivity)

lemma sqMLiftEval (hG : 0 < G) (hj : j ≤ k) (hk : k ≤ T.J)
    (he : ∀ a, ρ (e a) = ((G^(k-j):ℕ):ℤ)*σ a) (w : Fin q → SqMdDraw E B) :
    SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) (sqMLiftWord e w) =
      ((G^(k-j):ℕ):ℤ)*SqMdEval (SqMdRep σ (sqMLayerMod T G k)) w := by
  rw [SqMdEval,SqMdEval,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [sqMLiftWord,sqMLiftRep hG hj hk he,zsmul_eq_mul,Int.cast_id,mul_left_comm]

theorem sqMNormalized_lift (hG : 0 < G) (hj : j ≤ k) (hk : k < T.J)
    (he : ∀ a, ρ (e a) = ((G^(k-j):ℕ):ℤ)*σ a)
    (w : T.Sample E q B k) (hi : i ≤ T.index k w.2) :
    sqMNormalized T G j k i σ w =
      (sqMLayerMod T G j:ℤ)*sqMLiftDigit T k i w +
        (T.ratio i T.V:ℤ)*SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) (sqMLiftWord e w.1.1) := by
  rw [sqMLiftEval hG hj hk.le he,sqMLayerMod_chain G hj hk.le,sqMLiftDigit,sqMNormalized,
    T.localLabel_eq,T.ratio_chain hi (SqAnTower.index_valid hk w.2).le]
  unfold SqAnTower.localRatio
  push_cast
  ring

lemma sqMNormalized_eval (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ)
    (w : T.Sample A q B j) (hi : i ≤ T.index j w.2) :
    sqMNormalized T G j j i ρ w =
      (sqMLayerMod T G j:ℤ)*sqMLiftDigit T j i w +
        (T.ratio i T.V:ℤ)*SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) w.1.1 :=
  sqMNormalized_lift (e:=id) hG le_rfl hj (by simp) w hi

end


section
open Finset

open scoped Classical BigOperators


def SqAnTower.grid (T : SqAnTower) (P i : ℕ) :=
  T.ratio i T.V * T.t^(T.F*(T.V+1)) * P

def SqAnTower.window (T : SqAnTower) (P i : ℕ) :=
  T.t^10 * T.t^(T.F*i) * P

noncomputable def SqAnTower.pitch (T : SqAnTower) (m P i : ℕ) : ℝ :=
  1/((m:ℝ)*T.grid P i)

noncomputable def SqAnTower.slope (T : SqAnTower) (P j i : ℕ) : ℝ :=
  T.N j i/(T.grid P (T.level j i):ℝ)

variable {T : SqAnTower} {P i l j m : ℕ}

theorem SqAnTower.grid_mul (T : SqAnTower) (P : ℕ) (hi : i ≤ T.V) :
    T.Q i*T.grid P i = T.Q T.V*T.t^(T.F*(T.V+1))*P := by
  rw [SqAnTower.grid,← mul_assoc,← mul_assoc,T.ratio_mul hi]

theorem SqAnTower.grid_root (T : SqAnTower) (P : ℕ) (hi : i ≤ T.V) (hv : 0 < T.V) :
    T.Q i*T.grid P i = T.R 0*P := by
  rw [T.grid_mul P hi,T.R_eq,SqAnTower.exponent,SqAnLevelPower,ite_eq_right hv.ne,
    Nat.sub_zero]

theorem SqAnTower.grid_pos (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P) (hi : i ≤ T.V) :
    0 < T.grid P i :=
  Nat.mul_pos (Nat.mul_pos (T.ratio_pos hi) (pow_pos ht _)) hp

theorem SqAnTower.grid_chain (T : SqAnTower) (P : ℕ) (hi : i ≤ l) (hl : l ≤ T.V) :
    T.grid P i = T.ratio i l * T.grid P l := by
  rw [SqAnTower.grid,SqAnTower.grid,T.ratio_chain hi hl]
  simp only [mul_assoc]

theorem SqAnTower.grid_window (T : SqAnTower) (P : ℕ) (hi : i < T.V) :
    T.grid P i * T.t^10 = T.start i * T.window P i := by
  have he : T.F*(T.V+1) = T.exponent i + T.F*i := by
    rw [SqAnTower.exponent,SqAnLevelPower,ite_eq_right hi.ne,← mul_add]
    congr 1; omega
  rw [SqAnTower.grid,he,pow_add,SqAnTower.start,SqMdStart,SqAnTower.window,
    SqAnTower.ratio]
  ring

theorem SqAnTower.window_pos (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P) (i : ℕ) :
    0 < T.window P i := Nat.mul_pos (Nat.mul_pos (pow_pos ht _) (pow_pos ht _)) hp

theorem SqAnTower.window_mono (T : SqAnTower) (ht : 0 < T.t) (P : ℕ) (hi : i ≤ l) :
    T.window P i ≤ T.window P l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right ht (Nat.mul_le_mul_left _ hi)))

theorem SqAnTower.window_sep (T : SqAnTower) (ht : 0 < T.t) (P : ℕ) (hi : i < l) :
    T.t^T.F*T.window P i ≤ T.window P l := by
  refine le_trans (le_of_eq ?_) (T.window_mono ht P hi)
  rw [SqAnTower.window,SqAnTower.window,Nat.succ_eq_add_one,mul_add,mul_one,pow_add]
  ring

theorem SqAnTower.pitch_pos (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P)
    (hm : 0 < m) (hi : i ≤ T.V) : 0 < T.pitch m P i := by
  have := T.grid_pos ht hp hi
  unfold SqAnTower.pitch
  positivity

theorem SqAnTower.pitch_mul (T : SqAnTower) (hm : 0 < m) (P i : ℕ) :
    (m:ℝ)*T.pitch m P i = 1/(T.grid P i:ℝ) := by
  rw [SqAnTower.pitch,← div_div,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]

theorem SqAnTower.pitch_chain (T : SqAnTower) (m P : ℕ) (hi : i ≤ l) (hl : l ≤ T.V) :
    T.pitch m P l = T.ratio i l * T.pitch m P i := by
  have hu : (T.ratio i l:ℝ) ≠ 0 := by exact_mod_cast (T.ratio_pos hi).ne'
  rw [SqAnTower.pitch,SqAnTower.pitch,T.grid_chain P hi hl,Nat.cast_mul,
    mul_left_comm (m:ℝ),← mul_div_assoc,mul_div_mul_left _ _ hu]

end



section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

noncomputable def sqMCodeRow (T : SqAnTower) (h : SqTwKills A m ρ)
    (j i : ℕ) (w : T.Sample J d B j) : sqMCode h (T.ratio i T.V) :=
  sqMCodeMap h _ (SqAnWord w.1.1,T.norm j i w)

noncomputable abbrev sqMCodeAt (T : SqAnTower) (h : SqTwKills A m ρ) (P i : ℕ) :=
  sqMCodeFreq h (T.ratio i T.V) (T.pitch m P i)

lemma sqMCodeRow_label (h : SqTwKills A m ρ) (hj : j < T.J) (w : T.Sample J d B j)
    (hi : i ≤ T.index j w.2) :
    sqMCodeL h _ (sqMCodeRow T h j i w) =
      (T.ratio i (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w := by
  rw [sqMCodeRow,sqMCodeMap_label,←sqMDot_int,SqAnWord_eval,T.localLabel_norm hj m ρ w hi, add_comm]

lemma sqMCodeRow_lift (h : SqTwKills A (sqMLayerMod T G j) ρ) (hG : 0 < G)
    (hj : j ≤ k) (hk : k < T.J) {e : E → J} {σ : E → ℤ}
    (he : ∀ a, ρ (e a) = ((G^(k-j):ℕ):ℤ)*σ a)
    (w : T.Sample E d B k) (hi : i ≤ T.index k w.2) :
    sqMCodeL h _ (sqMCodeMap h (T.ratio i T.V)
      (SqAnWord (sqMLiftWord e w.1.1),sqMLiftDigit T k i w)) =
        sqMNormalized T G j k i σ w := by
  rw [sqMCodeMap_label,←sqMDot_int,SqAnWord_eval,sqMNormalized_lift hG hj hk he w hi, add_comm]

lemma sqMCodeRow_change (h : SqTwKills A m ρ) (P : ℕ) (hj : j < T.J)
    (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ)
    (w : T.Sample J d B j) (hi : i ≤ l) (hl : l ≤ T.index j w.2) :
    sqMCodeAt T h P i a n (sqMCodeRow T h j i w) =
      sqMCodeAt T h P l a n (sqMCodeRow T h j l w) := by
  have hv := hl.trans (SqAnTower.index_valid hj w.2).le
  have he := T.ratio_chain hi hv
  have hf := sqMCodeChange_freq h he (T.pitch_chain m P hi hv) a n
  unfold sqMCodeAt sqMCodeRow
  rw [←hf,T.norm_chain j w hi hl,←sqMCodeMap_inc h he]
  rfl

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

noncomputable def sqMCodeData (T : SqAnTower) (j : ℕ) (w : T.Sample J d B j) :
    Option (Option J) → ℤ
  | none => T.raw j w
  | some none => 1
  | some (some b) => SqAnWord w.1.1 b

noncomputable def sqMCodeTest (T : SqAnTower) (h : SqTwKills A m ρ)
    (P j : ℕ) (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ)
    (g : UnitAddCircle) (x : J → ℝ) (w : T.Sample J d B j) : UnitAddCircle :=
  sqMCodeAt T h P 0 a n (sqMCodeRow T h j 0 w) + g + SqAnMod (SqMdEval x w.1.1)

theorem sqMCodeTest_linear (T : SqAnTower) (h : SqTwKills A m ρ)
    (P j : ℕ) (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ)
    (g : UnitAddCircle) (x : J → ℝ) :
    sqMLinear (sqMCodeData T j (d:=d) (B:=B)) (sqMCodeTest T h P j a n g x) := by
  let c := sqMCodeAt T h P 0 a n
  let r : Option (Option J) → UnitAddCircle
    | none => c (sqMCodeY h _)
    | some none => g
    | some (some b) => c (sqMCodeU h _ b) + SqAnMod (x b)
  refine ⟨r,fun w => ?_⟩
  have he := T.norm_mul j w (Nat.zero_le _)
  rw [T.Q_zero,Nat.cast_one,one_mul] at he
  rw [sqMCodeTest,sqMCodeRow,sqMCodeMap_char,he,←SqAnWord_eval,sqMMapDot,
    sqMTestPhase,Fintype.sum_option,Fintype.sum_option]
  simp only [sqMCodeData,r,one_smul,SqAnDot,Function.comp_apply,smul_add,sum_add_distrib]
  unfold c
  abel

theorem sqMCodeTest_display (h : SqTwKills A m ρ) (P : ℕ) (hj : j < T.J) (i : ℕ)
    (p : SqTrLaw) (a : p.ι → SqTwQuot A →+ UnitAddCircle) (n : p.ι → ℤ)
    (g : p.ι → UnitAddCircle) (x : p.ι → J → ℝ) :
    sqMDisplay p g (fun t => sqMCodeAt T h P (T.level j i) (a t) (n t))
      (fun t => sqMCodeTest T h P j (a t) (n t) (g t) (x t))
      (fun t w => SqMdEval (x t) w.1.1)
      (sqMCodeRow T h j (T.level j i) (d:=d) (B:=B)) (fun w => w.2.val) i := by
  intro t _ w hw
  have hl : T.level j i ≤ T.index j w.2 := Nat.add_le_add_left hw _
  dsimp only
  rw [sqMCodeTest,sqMCodeRow_change h P hj _ _ w (Nat.zero_le _) hl]
  rfl

theorem sqMCodeRow_at (h : SqTwKills A m ρ) (j : ℕ) (hi : i ≤ T.K)
    (w : T.SampleAt J d B j i) :
    let r := T.ratio (T.level j i) T.V
    sqMCodeRow T h j (T.level j i) (T.atLevel J d B j i w) =
      T.start (T.level j i) • sqMCodeY h r + SqMdEval (sqMCodeU h r) w.1.1 +
        w.2.val • sqMCodeY h r := by
  have he : T.level j i = T.index j (T.atLevel J d B j i w).2 :=
    congrArg (T.level j) (T.atLevel_index j hi w).symm
  have hs : T.norm j (T.level j i) (T.atLevel J d B j i w) =
      (T.digit j (T.atLevel J d B j i w):ℤ) := by
    rw [T.norm_eq _ _ _ he.le,←he,T.ratio_refl,Nat.cast_one,one_mul]
  rw [sqMCodeRow,sqMCodeMap_form,SqAnWord_eval,hs,natCast_zsmul]
  exact T.atLevel_affine j hi _ _ w

end


section
open Finset

open scoped Classical BigOperators

variable {R a b i j k : ℕ}

theorem SqAnBound_product (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a*b ≤ R^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem SqAnBound_raise (ha : a ≤ R^i) (k : ℕ) :
    a^k ≤ R^(i*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha _

theorem SqAnBound_grow (hr : 2 ≤ R) (ha : a ≤ R^i) (hi : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by omega) hi)

theorem SqAnBound_sum (hr : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j)
    (hi : i+1 ≤ k) (hj : j+1 ≤ k) : a+b ≤ R^k := by
  have he := Nat.add_le_add (SqAnBound_grow hr ha (by omega : i ≤ k-1))
    (SqAnBound_grow hr hb (by omega : j ≤ k-1))
  rw [← two_mul] at he
  refine he.trans ((Nat.mul_le_mul_right _ hr).trans ?_)
  rw [← pow_succ',Nat.sub_add_cancel (by omega)]

theorem SqAnBound_factorial {n : ℕ} (hn : n ≤ R^i) :
    n.factorial ≤ R^(i*n) :=
  (Nat.factorial_le_pow n).trans (SqAnBound_raise hn n)

theorem SqAnBound_coeff (hr : 2 ≤ R) :
    16+2*(R*R^100) ≤ R^103 := by
  have h₁ : 16 ≤ R^4 := (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left hr _)
  have h₂ : R ≤ R^1 := (pow_one _).ge
  have h₃ := SqAnBound_product (hr.trans h₂) (SqAnBound_product h₂ (le_refl (R^100)))
  exact SqAnBound_sum hr h₁ h₃ (by decide) (by decide)

theorem SqAnBound_arity (hr : 2 ≤ R) : 1100 ≤ R^11 :=
  (by decide : 1100 ≤ 2^11).trans (Nat.pow_le_pow_left hr _)

theorem SqAnBound_det {n d : ℕ} (hr : 2 ≤ R)
    (hn : n ≤ R^11) (hd : d ≤ R^483) :
    sqMDetBound n d ≤ R^(495*n) := by
  have he := SqAnBound_sum hr hd (show 1 ≤ R^0 by simp) (by decide : 483+1 ≤ 484) (by decide)
  rw [sqMDetBound,show 495*n = 11*n+484*n by omega]
  exact SqAnBound_product (SqAnBound_factorial hn) (SqAnBound_raise he n)

theorem SqAnMaxDet (hr : 2 ≤ R) : sqMMaxDet R ≤ R^544500 := by
  rw [show (544500:ℕ) = 495*1100 by decide]
  exact SqAnBound_det hr (SqAnBound_arity hr)
    (by
      rw [show (483:ℕ) = 103+380 by decide]
      exact SqAnBound_product (SqAnBound_coeff hr) le_rfl)

theorem SqAnError_scale (k D E N W : ℕ) :
    sqMError k D (E*W) N W = (k*(2*N)*(k*sqMDetBound k D*E) + sqMDetBound k D*2)*W := by
  unfold sqMError
  ring

theorem SqAnError_price {n D E N : ℕ} (hr : 2 ≤ R) (hn : n ≤ R^11)
    (hD : sqMDetBound n D ≤ R^544500) (hE : E ≤ R^103) (hN : N ≤ R^380) :
    n*(2*N)*(n*sqMDetBound n D*E) + sqMDetBound n D*2 ≤ R^600000 := by
  have h₂ := hr.trans (show R ≤ R^1 from (pow_one _).ge)
  have ha := SqAnBound_product hn (SqAnBound_product h₂ hN)
  have hb := SqAnBound_product (SqAnBound_product hn hD) hE
  exact SqAnBound_sum hr (SqAnBound_product ha hb) (SqAnBound_product hD h₂) (by decide) (by decide)

theorem SqAnMaxError (hr : 2 ≤ R) (W : ℕ) : sqMMaxError R W ≤ R^600000*W := by
  rw [sqMMaxError,SqAnError_scale]
  exact Nat.mul_le_mul_right W (SqAnError_price hr (SqAnBound_arity hr) (SqAnMaxDet hr)
    (SqAnBound_coeff hr) le_rfl)

end


section
open Finset

open scoped Classical BigOperators

noncomputable def SqAnTower.mesh (T : SqAnTower) : ℝ := (T.t:ℝ)^10/(T.t:ℝ)^(2*T.F)

variable {T : SqAnTower} {P i l j m : ℕ}

theorem SqAnTower.start_large (T : SqAnTower) (ht : 0 < T.t) (hi : i < T.V) :
    T.ratio i T.V * T.t^(2*T.F) ≤ T.start i :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (SqAnTower.exponent_ge hi))

theorem SqAnTower.start_pos (T : SqAnTower) (ht : 0 < T.t) (hi : i < T.V) :
    0 < T.start i :=
  lt_of_lt_of_le (Nat.mul_pos (T.ratio_pos hi.le) (pow_pos ht _)) (T.start_large ht hi)

theorem SqAnTower.window_start (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P) (hi : i < T.V) :
    (T.window P i:ℝ) * T.start i / T.grid P i = (T.t:ℝ)^10 := by
  have hh : (0:ℝ) < T.grid P i := Nat.cast_pos.mpr (T.grid_pos ht hp hi.le)
  rw [div_eq_iff hh.ne',mul_comm,mul_comm ((T.t:ℝ)^10)]
  exact_mod_cast (T.grid_window P hi).symm

theorem SqAnTower.window_mesh (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P) (hi : i < T.V) :
    (T.window P i:ℝ) * T.ratio i T.V / T.grid P i ≤ T.mesh := by
  have hh : (0:ℝ) < T.grid P i := Nat.cast_pos.mpr (T.grid_pos ht hp hi.le)
  have he : (T.ratio i T.V:ℝ) * (T.t:ℝ)^(2*T.F) ≤ T.start i := by
    exact_mod_cast T.start_large ht hi
  rw [SqAnTower.mesh,le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_assoc]
  refine le_trans ?_ (T.window_start ht hp hi).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) hh.le

theorem SqAnTower.window_grid (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P) (hi : i < T.V) :
    (T.window P i:ℝ)/T.grid P i ≤ T.mesh := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (T.window_mesh ht hp hi)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast (show 1 ≤ T.ratio i T.V from T.ratio_pos hi.le))

theorem SqAnTower.window_pitch (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P)
    (hm : 0 < m) (hi : i < T.V) :
    (T.window P i:ℝ)*T.pitch m P i ≤ T.mesh := by
  have hh : (0:ℝ) < T.grid P i := Nat.cast_pos.mpr (T.grid_pos ht hp hi.le)
  rw [SqAnTower.pitch,← mul_div_assoc,mul_one]
  refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hh ?_) (T.window_grid ht hp hi)
  exact le_mul_of_one_le_left hh.le (by exact_mod_cast (show 1 ≤ m from hm))

theorem SqAnTower.window_slope (T : SqAnTower) (ht : 0 < T.t) (hp : 0 < P)
    (hj : j < T.J) (hi : i ≤ T.K) :
    (T.window P (T.level j i):ℝ)*|T.slope P j i| ≤ 2*(T.t:ℝ)^10 := by
  have hv := (T.level_lt j hi).trans_le (SqAnTower.end_le hj)
  have hs : (1:ℝ) ≤ T.start (T.level j i) := by
    exact_mod_cast (show 1 ≤ T.start (T.level j i) from T.start_pos ht hv)
  have hn : (T.N j i:ℝ) ≤ 2*T.start (T.level j i) := by
    rw [SqAnTower.N,Nat.cast_add,Nat.cast_one]
    linarith
  rw [SqAnTower.slope,abs_of_nonneg (by positivity),← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [mul_left_comm, mul_div_assoc,T.window_start ht hp hv]

theorem SqAnTower.grid_margin (T : SqAnTower) (P : ℕ)
    (hj : j < T.J) (hi : i ≤ T.K) :
    T.grid P (T.level j i) * T.t^10 ≤ T.window P (T.level j i) * T.N j i := by
  rw [T.grid_window P ((T.level_lt j hi).trans_le (SqAnTower.end_le hj)),mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i l m : ℕ}

theorem SqAnTower.R_separate (T : SqAnTower) (ht : 0 < T.t) (hl : l < i) (hi : i < T.V) :
    T.t^T.F*T.R i ≤ T.R l := by
  have he : T.F+T.exponent i ≤ T.exponent l := by
    rw [SqAnTower.exponent,SqAnTower.exponent,SqAnLevelPower,SqAnLevelPower,
      ite_eq_right hi.ne,ite_eq_right (hl.trans hi).ne,add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [T.R_eq,T.R_eq,mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht he)

theorem SqAnTower.grid_R (T : SqAnTower) (P : ℕ) (hl : l < T.V) :
    T.window P l*T.R l = (T.Q l*T.grid P l)*T.t^10 := by
  rw [← SqAnTower.start_mul hl.le,mul_assoc (T.Q l) (T.grid P l),T.grid_window P hl]
  ring

theorem SqAnTower.grid_dominates (T : SqAnTower) (ht : 0 < T.t) (P : ℕ)
    (hl : l < T.V) : P*T.R l ≤ T.Q l*T.grid P l := by
  have he : T.exponent l ≤ T.F*(T.V+1) := by
    rw [SqAnTower.exponent,SqAnLevelPower,ite_eq_right hl.ne]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [T.grid_mul P hl.le,T.R_eq,mul_comm P]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht he))

theorem SqAnGrid_max_scale (hr : 2 ≤ R) (he : T.t = R^1000) (hF : 1000 ≤ T.F) :
    3*R^600000*R^1100*T.t^10 ≤ T.t^T.F := by
  have hc : 3 ≤ R^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hr _)
  rw [he,← pow_mul,← pow_mul]
  have hu := SqAnBound_product (SqAnBound_product hc (le_refl (R^600000))) (le_refl (R^1100))
  exact SqAnBound_grow hr (SqAnBound_product hu (le_refl (R^(1000*10)))) (by omega)

theorem SqAnTower.grid_error_nat (T : SqAnTower) (hr : 2 ≤ R)
    (he : T.t = R^1000) (hF : 1000 ≤ T.F) (P : ℕ) (hl : l < i) (hi : i < T.V) :
    3*T.R i*sqMMaxError R (T.window P l)*R^1100 ≤ T.Q l*T.grid P l := by
  have ht : 0 < T.t := he.symm ▸ pow_pos (by omega : 0 < R) _
  have hx := T.R_separate ht hl hi
  have hu := SqAnGrid_max_scale hr he hF
  have hw := T.grid_R P (hl.trans hi)
  have hc := SqAnMaxError hr (T.window P l)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 10)
  calc
    _ ≤ 3*T.R i*(R^600000*T.window P l)*R^1100*T.t^10 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
    _ = T.window P l*((3*R^600000*R^1100*T.t^10)*T.R i) := by ring
    _ ≤ T.window P l*T.R l :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hu).trans hx)
    _ = _ := hw

theorem SqAnTower.grid_unit_nat (T : SqAnTower) (hr : 2 ≤ R)
    (he : T.t = R^1000) (hp : T.t^100 ≤ P) (hl : l < T.V) :
    3*T.R l*R^1100 ≤ 2*(T.Q l*T.grid P l) := by
  have ht : 0 < T.t := he.symm ▸ pow_pos (by omega : 0 < R) _
  have hc : 3 ≤ R^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hr _)
  have hd : 3*R^1100 ≤ T.t^100 := by
    rw [he,← pow_mul]
    exact SqAnBound_grow hr (SqAnBound_product hc le_rfl) (by decide)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (hd.trans hp)).trans
    ((T.grid_dominates ht P hl).trans (Nat.le_mul_of_pos_left _ (by decide)))

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i l m : ℕ}

theorem SqAnGrid_time (hr : 2 ≤ R) (he : T.t = R^1000) : 2 ≤ T.t := by
  rw [he]
  exact hr.trans (le_self_pow₀ (show 1 ≤ R by omega) (by decide))

theorem SqAnTower.grid_error (T : SqAnTower) (hr : 2 ≤ R)
    (he : T.t = R^1000) (hF : 1000 ≤ T.F) (hp : 0 < P) (hm : 0 < m)
    (hl : l < i) (hi : i < T.V) :
    3*(T.R i:ℝ)/T.Q l * m * ((sqMMaxError R (T.window P l):ℝ)*T.pitch m P l) ≤
      1/(R:ℝ)^1100 := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have hg : (0:ℝ) < T.grid P l := Nat.cast_pos.mpr (T.grid_pos ht hp (hl.trans hi).le)
  have hq : (0:ℝ) < T.Q l := Nat.cast_pos.mpr (T.Q_pos _)
  have hu : 3*(T.R i:ℝ)*sqMMaxError R (T.window P l)* (R:ℝ)^1100 ≤ T.Q l*T.grid P l :=
    by exact_mod_cast T.grid_error_nat hr he hF P hl hi
  rw [mul_assoc,mul_left_comm (m:ℝ),T.pitch_mul hm,← mul_div_assoc,mul_one,
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem SqAnTower.grid_unit (T : SqAnTower) (hr : 2 ≤ R)
    (he : T.t = R^1000) (hp : T.t^100 ≤ P) (hl : l < T.V) :
    (3*(T.R l:ℝ)/T.Q l)/(2*T.grid P l) ≤ 1/(R:ℝ)^1100 := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have hg : (0:ℝ) < T.grid P l :=
    Nat.cast_pos.mpr (T.grid_pos ht ((pow_pos ht _).trans_le hp) hl.le)
  have hq : (0:ℝ) < T.Q l := Nat.cast_pos.mpr (T.Q_pos _)
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_left_comm (T.Q l:ℝ)]
  exact_mod_cast T.grid_unit_nat hr he hp hl

theorem SqAnTower.mesh_small (T : SqAnTower) (hr : 2 ≤ R)
    (he : T.t = R^1000) (hF : 100 ≤ T.F) : T.mesh ≤ 1/(R:ℝ)^15000 := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  rw [SqAnTower.mesh,he,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ hr' (by omega)

theorem SqAnTower.grid_mesh (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 100 ≤ T.F) (hp : 0 < P) (hm : 0 < m) (hl : l < T.V) :
    (T.window P l:ℝ) * m * T.ratio l T.V * T.pitch m P l ≤ 1/(R:ℝ)^15000 := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  rw [mul_right_comm _ (m:ℝ),mul_assoc,T.pitch_mul hm,← mul_div_assoc,mul_one]
  exact (T.window_mesh ht hp hl).trans (T.mesh_small hr he hF)

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i l j m : ℕ}

theorem SqAnGrid_cast (hr : 2 ≤ R) : 1 < (R:ℝ) :=
  by exact_mod_cast (show 1 < R from hr)

set_option maxRecDepth 16384 in
theorem SqAnTower.grid_narrow (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 100 ≤ T.F) (hp : 0 < P) (hm : 0 < m) (hl : l < T.V) :
    (T.window P l:ℝ)*T.pitch m P l < 1 := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have aux (x : ℝ) (k : ℕ) (hk : k ≠ 0) (hx : x ≤ 1/(R:ℝ)^k) : x < 1 := by
    refine hx.trans_lt ?_
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact one_lt_pow₀ (SqAnGrid_cast hr) hk
  exact aux _ 15000 (by decide) ((T.window_pitch ht hp hm hl).trans (T.mesh_small hr he hF))

theorem SqAnTower.grid_width (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (P : ℕ) (hj : j < T.J) (hi : i ≤ T.K) :
    (T.grid P (T.level j i):ℝ)*R^6000 ≤
      (T.window P (T.level j i):ℝ)*((1/(R:ℝ)^2000)*T.N j i) := by
  have hr' := SqAnGrid_cast hr
  have hh : (R:ℝ)^6000*(R:ℝ)^2000 ≤ (T.t:ℝ)^10 := by
    rw [← pow_add,he,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ hr'.le (by decide)
  rw [one_div,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast T.grid_margin P hj hi

theorem SqAnTower.grid_fiber_width (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 100 ≤ T.F) (hp : 0 < P) (hj : j < T.J) (hi : i ≤ T.K) :
    2*(T.window P (T.level j i):ℝ)*|T.slope P j i| ≤
      ((1/(R:ℝ)^930)/2)*T.N j i := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have he' := (T.level_lt j hi).trans_le (SqAnTower.end_le hj)
  have hm := (T.window_grid ht hp he').trans (T.mesh_small hr he hF)
  have hr' := SqAnGrid_cast hr
  have hs : (4:ℝ)*(R:ℝ)^930 ≤ (R:ℝ)^15000 := by
    have hh : (4:ℝ) ≤ (R:ℝ)^2 :=
      (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) _)
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hr'.le (by decide)
  have hv : 2*(1/(R:ℝ)^15000) ≤ (1/(R:ℝ)^930)/2 := by
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  rw [SqAnTower.slope,abs_of_nonneg (by positivity)]
  calc
    _ = (2*((T.window P (T.level j i):ℝ) / T.grid P (T.level j i)))*T.N j i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm
      (by norm_num : (0:ℝ) ≤ 2)).trans hv) (Nat.cast_nonneg _)

theorem SqAnTower.grid_negligible (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 1000 ≤ T.F) (hp : 0 < P) (hm : 0 < m) (hl : l < i) (hi : i < T.V) :
    3*(T.R i:ℝ)/T.Q l * m * (2*(T.window P l:ℝ)*T.pitch m P l) ≤ 1/(R:ℝ)^1100 := by
  have hd : 2*T.window P l ≤ R^600000*T.window P l :=
    Nat.mul_le_mul_right _ (hr.trans (le_self_pow₀ (show 1 ≤ R by omega) (by decide)))
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have hg : (0:ℝ) < T.grid P l := Nat.cast_pos.mpr (T.grid_pos ht hp (hl.trans hi).le)
  have hq : (0:ℝ) < T.Q l := Nat.cast_pos.mpr (T.Q_pos _)
  have hu : 3*T.R i*(2*T.window P l)*R^1100 ≤ T.Q l*T.grid P l := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 10)
    have h₁ := T.R_separate ht hl hi
    have h₂ := SqAnGrid_max_scale hr he hF
    calc
      _ ≤ 3*T.R i*(R^600000*T.window P l)*R^1100*T.t^10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
      _ = T.window P l*((3*R^600000*R^1100*T.t^10)*T.R i) := by ring
      _ ≤ T.window P l*T.R l :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h₂).trans h₁)
      _ = _ := T.grid_R P (hl.trans hi)
  rw [mul_assoc,mul_left_comm (m:ℝ),T.pitch_mul hm,← mul_div_assoc,mul_one,
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hu

end



section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

structure sqMCodeScale (T : SqAnTower) (m P R j : ℕ) : Prop where
  height : 2 ≤ R
  time : T.t = R^1000
  gap : 1000 ≤ T.F
  refineGrid : T.t^100 ≤ P
  layer : j < T.J
  order : T.base ≤ T.cut
  rough : SqTwRough T.cut m

variable {R H : ℕ}

lemma sqMCodeScale.two (c : sqMCodeScale T m P R j) : 2 ≤ T.t :=
  SqAnGrid_time c.height c.time

lemma sqMCodeScale.pos (c : sqMCodeScale T m P R j) : 0 < T.t :=
  Nat.zero_lt_two.trans_le c.two

lemma sqMCodeScale.fine (c : sqMCodeScale T m P R j) : 0 < P :=
  (pow_pos c.pos _).trans_le c.refineGrid

lemma sqMCodeScale.valid (c : sqMCodeScale T m P R j) (hi : i ≤ T.K) :
    T.level j i < T.V := (T.level_lt j hi).trans_le (SqAnTower.end_le c.layer)

lemma sqMCodeScale.coprime (c : sqMCodeScale T m P R j) (hi : i ≤ T.V) :
    (T.ratio i T.V).Coprime m :=
  Nat.Coprime.of_dvd_left ⟨T.Q i,by rw [mul_comm,T.ratio_mul hi]⟩
    (SqAnTower.Q_coprime c.rough c.order T.V)

lemma sqMCodeRestriction (c : sqMCodeScale T m P R j)
    (h : SqTwLocal A m H ρ) (p : SqTrLaw)
    (a : p.ι → SqTwQuot A →+ UnitAddCircle) (n : p.ι → ℤ) :
    sqMRestriction p
      (fun i t => sqMCodeAt T h.kills P (T.level j i) (a t) (n t))
      (fun i => sqMCodeL h.kills (T.ratio (T.level j i) T.V))
      (fun i => T.pitch m P (T.level j i)) (fun i => T.window P (T.level j i)) T.K := by
  refine ⟨fun i hi => sqMCode_surjective h (c.coprime (c.valid hi).le),
    fun i hi => T.pitch_pos c.pos c.fine h.pos (c.valid hi).le,
    fun i hi => T.grid_narrow c.height c.time ((by decide : 100 ≤ 1000).trans c.gap)
      c.fine h.pos (c.valid hi),
    fun i l hil _ => T.window_mono c.pos P (Nat.add_le_add_left hil _),?_⟩
  intro i l hil hl
  have he : T.level j i ≤ T.level j l := Nat.add_le_add_left hil _
  have hv := (c.valid hl).le
  have hu := T.ratio_chain he hv
  have hp := T.pitch_chain m P he hv
  exact ⟨sqMCodeChange h.kills hu,sqMCodeChange_label _ hu hp,
    fun t _ => sqMCodeChange_freq _ hu hp _ _⟩

lemma sqMCodeScale.grid (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hi : i ≤ T.K) (a : SqTwQuot A →+ UnitAddCircle) (n : ℤ) :
    T.grid P (T.level j i) • sqMCodePi h _ (sqMCodeAt T h P (T.level j i) a n) = 0 :=
  sqMCodePi_grid h _ (T.pitch_mul hm _ _) (T.grid_pos c.pos c.fine (c.valid hi).le) a n

lemma sqMCodeRow_level (h : SqTwKills A m ρ) (hj : j < T.J)
    (w : T.Sample J d B j) (hi : w.2.val = i) :
    sqMCodeL h _ (sqMCodeRow T h j (T.level j i) w) = T.localLabel j m ρ w.2 w := by
  have he : T.level j i = T.index j w.2 := congrArg (T.level j) hi.symm
  rw [sqMCodeRow_label h hj w he.le,he,T.ratio_refl,Nat.cast_one,one_mul]

end





section
open Finset

variable {ι Γ E F J : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] {I : Type*}
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S : Finset ι} {u : ι → Γ}
    {r a h k N P H : ℕ} {n : Fin r → ι → ℤ} {v : Fin r → E}
    {B D ε E₀ C M J₀ : ℝ} {Z : Finset (SqTgGroup Γ r)} {b : ι → ℤ} {π grade : Γ →+ ℤ} {g : Γ}
    {κ : J → Γ} {L : F →ₗ[ℝ] (Γ →+ ℝ)} {q : SqTrFamily Γ F S r}

lemma SqTr_resid_one {η : Fin r → ℝ} (hη : ∀ j, |η j| ≤ M)
    (hr : SqTgResidual A u S n v E₀) (hC : 0 ≤ C) (he : E₀ ≤ C^2)
    (i : ι) (hi : i ∈ S) :
    |SqTrResid A v η (SqTgRows u n i)| ≤ (r:ℝ)*(M*C) :=
  SqTrResid_le hη fun j => SqTgEnergy_bound (x := SqTgResid A u n v j) hi hC ((hr j).trans he)

lemma SqTr_l1 {y : ι → ℝ} (h : SqTgEnergy S y ≤ E₀) (hc : 0 ≤ J₀)
    (hs : S.card*E₀ ≤ J₀^2) : ∑ i ∈ S, |y i| ≤ J₀ := by
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |y i|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at hh
  refine (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) hc).mp ?_
  exact hh.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hs)

lemma SqTr_resid_sum {η : Fin r → ℝ} (hη : ∀ j, |η j| ≤ M)
    (hr : SqTgResidual A u S n v E₀) (hc : 0 ≤ J₀) (hs : S.card*E₀ ≤ J₀^2) :
    ∑ i ∈ S, |SqTrResid A v η (SqTgRows u n i)| ≤ (r:ℝ)*(M*J₀) := by
  have hj (j : Fin r) : ∑ i ∈ S, |η j * SqTgResid A u n v j i| ≤ M * J₀ := by
    simp only [abs_mul, ← mul_sum]
    exact mul_le_mul (hη j) (SqTr_l1 (hr j) hc hs)
      (sum_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hη j))
  change ∑ i ∈ S, |∑ j, η j * SqTgResid A u n v j i| ≤ _
  refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => hj j)

lemma SqTr_energy_perturb {y z : ι → UnitAddCircle} {d : ι → ℝ}
    (hy : ∑ i ∈ S, ‖y i‖ ≤ B) (hd : ∑ i ∈ S, |d i| ≤ D)
    (he : ∀ i ∈ S, y i = z i + (d i : UnitAddCircle)) :
    ∑ i ∈ S, ‖z i‖ ≤ B+D := by
  refine le_trans ?_ (add_le_add hy hd)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := norm_sub_le (y i) (d i : UnitAddCircle)
  rw [he i hi,add_sub_cancel_right] at hh
  rw [he i hi]
  exact hh.trans (add_le_add le_rfl (SqTr_mod_le _))

lemma SqTr_energy_shift {y z : ι → UnitAddCircle} (hy : ∑ i ∈ S, ‖y i‖ ≤ B)
    (he : ∀ i ∈ S, ‖y i - z i‖ ≤ D) :
    ∑ i ∈ S, ‖z i‖ ≤ B + S.card*D := by
  refine le_trans ?_ (add_le_add hy le_rfl)
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := norm_sub_le (y i) (y i - z i)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl (he i hi))

lemma SqTrFamily.Valid.energy (hq : q.Valid A u v n L b π grade g κ a h k N P H B D ε Z)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) :
    ∑ i ∈ S, ‖q.sample.theta t (SqTgRows u n i)‖ ≤ SqTrCost k N := by
  rw [← sum_attach S]
  simpa only [univ_eq_attach] using hq.accurate.energy ht

theorem SqTrFamily.Valid.bare (hq : q.Valid A u v n L b π grade g κ a h k N P H B D ε Z)
    (hg : ∀ i ∈ S, grade (u i) = 1) (hr : SqTgResidual A u S n v E₀)
    (hc : 0 ≤ J₀) (hs : S.card*E₀ ≤ J₀^2)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) :
    ∑ i ∈ S, ‖(q.part t).Y (u i) + ((q.part t).tau : UnitAddCircle) +
      (L (q.part t).phi (u i) : UnitAddCircle)‖ ≤
      SqTrCost k N + r * (1/(1000*H)*J₀) := by
  apply SqTr_energy_perturb (hq.energy ht) (SqTr_resid_sum (hq.parts t ht).tags hr hc hs)
  intro i hi
  rw [(hq.parts t ht).eq]
  simp only [SqTgRows,hg i hi,one_zsmul]

end





section
open Finset
open scoped BigOperators

variable {ι J I Γ K Ω D : Type*} [Fintype ι] [AddCommGroup Γ] {rel : J → ι → ℤ}
    {s L : ℝ} {β : ι → ℝ} {α : ι → Γ} {e g : Γ}
    {A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R H T r B : ℕ} {v : Fin r → SqAnSpace rel}
    {q : SqTrFamily Γ (SqAnKer rel) I r} {f : q.sample.law.ι → Γ →+ UnitAddCircle}
    {err : q.sample.law.ι → ℝ} {t : q.sample.law.ι}

lemma SqTrCorrected.coordinate (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (i : ι) : ‖q.coeff t i‖ ≤ 1/(R:ℝ)^480 := by
  refine le_trans ?_ (hc.main t ht)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← q.coeff_sq,Real.norm_eq_abs,sq_abs]
  exact single_le_sum (f:=fun i => (q.coeff t i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma SqTrCorrected.dot (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (w : ι → ℤ) :
    |SqAnDot w (q.coeff t)| ≤ SqAnLength w * (1/(R:ℝ)^480) := by
  rw [← Real.norm_eq_abs]
  exact SqAnDot_norm _ _ (hc.coordinate ht)

lemma SqTrCorrected.grade_error (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) :
    ‖q.gradePhase A v g t - ((q.part t).tau : UnitAddCircle)‖ ≤ r*(1/(1000*H)/2:ℝ) := by
  rw [hc.actual t ht,add_sub_cancel_left]
  exact (SqTr_mod_le _).trans (SqTrResid_round (hc.tags t ht) _)

lemma SqTrCorrected.scalar_error (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (z : Γ) :
    ‖(q.part t).Y z - f t z‖ ≤ 1/(2*T) * |SqTrScalarMap A L z| := by
  rw [hc.split t ht,add_sub_cancel_left]
  exact (SqTr_mod_le _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hc.error t ht) (abs_nonneg _)))

lemma SqTrCorrected.form (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (ht : t ∈ q.sample.law.good) (w : ι → ℤ) (z k : ℤ) (n : Fin r → ℤ) :
    let y := SqAnForm α e g w z k
    q.sample.theta t (y,n) =
      f t y + ((SqAnDot w (q.coeff t) : ℝ) : UnitAddCircle) +
      (↑(err t * ((z:ℝ) + SqAnDot w β)) : UnitAddCircle) +
      k • ((q.part t).tau : UnitAddCircle) +
      (SqTrResid A v (q.part t).eta (y,n) : UnitAddCircle) := by
  dsimp only
  rw [hc.raw t ht]
  simp only [SqTrMainEval_form hl.model hl.mainScale, SqTrScalarMap_form hl.model hl.scalarScale,
    hl.grade_form]
  rfl

variable [Fintype D]

lemma SqTrCorrected.word (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) (w : D → SqMdDraw ι B) :
    |SqMdEval (q.coeff t) w| ≤ (Fintype.card D:ℝ)*B * (1/(R:ℝ)^480) := by
  rw [← SqAnWord_eval]
  exact (hc.dot ht _).trans (mul_le_mul_of_nonneg_right (SqAnWord_length _) (by positivity))

lemma SqTrCorrected.diff (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (ht : t ∈ q.sample.law.good) {u : q.sample.law.ι} (hu : u ∈ q.sample.law.good)
    (hcost : 2*((Fintype.card D:ℝ)*B * (1/(R:ℝ)^480)) ≤ 1/16) (w : D → SqMdDraw ι B) :
    |SqMdEval (q.coeff t) w - SqMdEval (q.coeff u) w| ≤ 1/16 := by
  refine (abs_sub _ _).trans ((add_le_add (hc.word ht w) (hc.word hu w)).trans ?_)
  rwa [← two_mul]

noncomputable def SqTrFamily.test (q : SqTrFamily Γ (SqAnKer rel) I r)
    (A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → SqAnSpace rel)
    (α : ι → Γ) (e g : Γ) (f : q.sample.law.ι → Γ →+ UnitAddCircle)
    (W : Ω → D → SqMdDraw ι B) (z : Ω → ℤ) (t : q.sample.law.ι) (i : Ω) : UnitAddCircle :=
  f t (SqAnForm α e g (SqAnWord (W i)) (z i) 1) + q.gradePhase A v g t +
    ((SqMdEval (q.coeff t) (W i) : ℝ) : UnitAddCircle)

variable {S : Finset I} {w : I → D → SqMdDraw ι B} {z : I → ℤ} {n : Fin r → I → ℤ}
    {b : I → ℤ} {a h k N P : ℕ} {B₁ U ε E₀ C J₀ : ℝ} {Z : Finset (SqTgGroup Γ r)}

theorem SqTrFamily.Valid.test_energy [Fintype K] {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    (hq : q.Valid A (SqAnRows α e g (SqAnWord ∘ w) z) v n (SqTrMainEval A s) b π grade
      g κ a h k N P H B₁ U ε Z)
    (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hr : SqTgResidual A (SqAnRows α e g (SqAnWord ∘ w) z) S n v E₀)
    (hj : 0 ≤ J₀) (hs : S.card*E₀ ≤ J₀^2)
    (hz : ∀ i ∈ S, |(z i:ℝ) + SqAnDot (SqAnWord (w i)) β| ≤ C)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) :
    ∑ i ∈ S, ‖q.test A v α e g f w z t i‖ ≤
      SqTrCost k N + r * (1/(1000*H)*J₀) +
        S.card * (1/(2*T)*C + r*(1/(1000*H)/2:ℝ)) := by
  have hb := hq.bare (fun _ _ => hl.grade_form _ _ _) hr hj hs ht
  apply SqTr_energy_shift hb
  intro i hi
  let y := SqAnForm α e g (SqAnWord (w i)) (z i) 1
  have he : SqTrMainEval A s (q.part t).phi y = SqMdEval (q.coeff t) (w i) := by
    rw [SqTrMainEval_form hl.model hl.mainScale,SqAnWord_eval]
    rfl
  change ‖(q.part t).Y y + ((q.part t).tau : UnitAddCircle) +
    (SqTrMainEval A s (q.part t).phi y : UnitAddCircle) -
    (f t y + q.gradePhase A v g t + ((SqMdEval (q.coeff t) (w i) : ℝ) : UnitAddCircle))‖ ≤ _
  rw [he,add_sub_add_right_eq_sub,add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ((hc.scalar_error ht y).trans ?_) ?_)
  · rw [SqTrScalarMap_form hl.model hl.scalarScale]
    exact mul_le_mul_of_nonneg_left (hz i hi) (by positivity)
  · rw [norm_sub_rev]
    exact hc.grade_error ht

end





section
open Finset
open scoped BigOperators

variable {ι J I Γ K Ω D X : Type} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {rel : J → ι → ℤ} {s L : ℝ} {β : ι → ℝ} {α : ι → Γ} {e g : Γ}
    {A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R H T r B : ℕ} {v : Fin r → SqAnSpace rel}
    {q : SqTrFamily Γ (SqAnKer rel) I r} {f : q.sample.law.ι → Γ →+ UnitAddCircle}
    {err : q.sample.law.ι → ℝ} {t : q.sample.law.ι} {W : Ω → D → SqMdDraw ι B} {z : Ω → ℤ}

noncomputable def SqTrFeatures (W : Ω → D → SqMdDraw ι B) (z : Ω → ℤ) (i : Ω) :
    ι ⊕ Fin 2 → ℤ := Sum.elim (SqAnWord (W i)) ![z i,1]

theorem SqTrFamily.linear (q : SqTrFamily Γ (SqAnKer rel) I r)
    (A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → SqAnSpace rel)
    (α : ι → Γ) (e g : Γ) (f : q.sample.law.ι → Γ →+ UnitAddCircle)
    (W : Ω → D → SqMdDraw ι B) (z : Ω → ℤ) (t : q.sample.law.ι) :
    sqMLinear (SqTrFeatures W z) (q.test A v α e g f W z t) := by
  refine ⟨Sum.elim (fun j => f t (α j) + SqTrMod (q.coeff t j))
    ![f t e,f t g + q.gradePhase A v g t],fun i => ?_⟩
  rw [sqMTestPhase,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [SqTrFeatures,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
    smul_add,one_zsmul,sum_add_distrib]
  rw [SqTrFamily.test,← SqAnWord_eval]
  change _ = _ + SqTrMod (SqAnDot (SqAnWord (W i)) (q.coeff t))
  simp only [SqAnForm,SqAnDot,map_add,map_sum,map_zsmul,one_zsmul]
  abel

theorem SqTrCorrected.display [AddCommGroup X]
    (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    {Y : q.sample.law.ι → X →+ UnitAddCircle} {row : Ω → X} {level : Ω → ℕ} {j : ℕ}
    (hy : ∀ t ∈ q.sample.law.good, ∀ i, j ≤ level i →
      Y t (row i) = f t (SqAnForm α e g (SqAnWord (W i)) (z i) 0)) :
    sqMDisplay q.sample.law (q.gradePhase A v g) Y (q.test A v α e g f W z)
      (fun t i => SqMdEval (q.coeff t) (W i)) row level j := by
  intro t ht i hi
  rw [SqTrFamily.test,hy t ht i hi]
  simp only [SqAnForm,one_zsmul,zero_smul,map_add,hc.axis,map_zero]

variable {S : Finset I} {x : I → Ω} {n : Fin r → I → ℤ}
    {b : I → ℤ} {a h k N P : ℕ} {B₁ U ε E₀ C J₀ E₁ : ℝ} {Z : Finset (SqTgGroup Γ r)}

theorem SqTrFamily.Valid.observed [Fintype K] {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    (hq : q.Valid A (SqAnRows α e g (SqAnWord ∘ (W ∘ x)) (z ∘ x)) v n
      (SqTrMainEval A s) b π grade g κ a h k N P H B₁ U ε Z)
    (hc : SqTrCorrected q f err κ e g A v π grade M R H T s L)
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hr : SqTgResidual A (SqAnRows α e g (SqAnWord ∘ (W ∘ x)) (z ∘ x)) S n v E₀)
    (hj : 0 ≤ J₀) (hs : S.card*E₀ ≤ J₀^2)
    (hz : ∀ i ∈ S, |(z (x i):ℝ) + SqAnDot (SqAnWord (W (x i))) β| ≤ C)
    (he : SqTrCost k N + r * (1/(1000*H)*J₀) +
        S.card * (1/(2*T)*C + r*(1/(1000*H)/2:ℝ)) ≤ E₁)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) :
    sqMObservedPhase (SqTrFeatures W z) x S E₁ (q.test A v α e g f W z t) :=
  ⟨q.linear A v α e g f W z t,(hq.test_energy hc hl hr hj hs hz ht).trans he⟩

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {I K Γ Λ : Type} [AddCommGroup Γ] {M R H u r : ℕ}
    {s L : ℝ} {v : J → Γ} {e g : Γ}
    {D : I → J → ℤ} {W : SqAnSpace D →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ}
    {Z : K → J → ℤ} {z : K → ℤ} {y : Fin r → SqAnSpace D}
    {q : SqTrFamily Γ (SqAnKer D) Λ r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}

def sqMCodeRep (T : SqAnTower) (h : SqTwKills A m ρ) (P u : ℕ)
    (v : J → Γ) (e g : Γ) (p : SqTrLaw) (f : p.ι → Γ →+ UnitAddCircle)
    (a : p.ι → SqTwQuot A →+ UnitAddCircle) (n : p.ι → ℤ) : Prop :=
  ∀ t ∈ p.good, sqMCodeLifted h (T.ratio u T.V) v e g (f t) (sqMCodeAt T h P u (a t) (n t))

theorem sqMCodeBridge (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hM : 0 < M) (hu : u ≤ T.V)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hs : ∀ i, (∃ j, A i = D j) ∨ ∃ j, A i = Z j)
    {b : I → ℤ} (hr : SqAnRelations D b (T.ratio u T.V) v e)
    (hk : ∀ j, π (SqTrKernelRows v e g Z z j) = 0)
    (hc : SqTrCorrected q f err (SqTrKernelRows v e g Z z) e g W y π grade
      M R H (T.grid P u) s L) :
    ∃ (a : q.sample.law.ι → SqTwQuot A →+ UnitAddCircle) (n : q.sample.law.ι → ℤ),
      sqMCodeRep T h P u v e g q.sample.law f a n := by
  have he (t : q.sample.law.ι) (ht : t ∈ q.sample.law.good) :=
    sqMCodeSplit (sqMCodeRel_of_rows hl h hm hM hs hr hk (hc.kernel t)) (hc.axis t)
      (T.pitch_mul hm P u) (T.grid_pos c.pos c.fine hu) (hc.grid t ht)
  choose! a n ha using he
  exact ⟨a,n,ha⟩

lemma sqMCodeRep.test {h : SqTwKills A m ρ}
    {a : q.sample.law.ι → SqTwQuot A →+ UnitAddCircle} {n : q.sample.law.ι → ℤ}
    (hr : sqMCodeRep T h P u v e g q.sample.law f a n)
    (hj : j < T.J) {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good)
    (W : SqAnSpace D →ₗ[ℝ] (Γ →+ ℝ)) (y : Fin r → SqAnSpace D)
    (w : T.Sample J d B j) (hu : u ≤ T.index j w.2) :
    sqMCodeTest T h P j (a t) (n t) (q.gradePhase W y g t) (q.coeff t) w =
      q.test W y v e g f (fun w : T.Sample J d B j => w.1.1) (T.norm j u) t w := by
  rw [sqMCodeTest,sqMCodeRow_change h P hj _ _ w (Nat.zero_le _) hu,
    SqTrFamily.test,hr t ht]
  rfl

lemma sqMCodeRep.observed {h : SqTwKills A m ρ}
    {a : q.sample.law.ι → SqTwQuot A →+ UnitAddCircle} {n : q.sample.law.ι → ℤ}
    (hr : sqMCodeRep T h P u v e g q.sample.law f a n)
    (hj : j < T.J) {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good)
    {x : E → T.Sample J d B j} {S : Finset E} {C : ℝ}
    (hu : ∀ i ∈ S, u ≤ T.index j (x i).2)
    (he : ∑ i ∈ S, ‖q.test W y v e g f
      (fun w : T.Sample J d B j => w.1.1) (T.norm j u) t (x i)‖ ≤ C) :
    sqMObservedPhase (sqMCodeData T j) x S C
      (sqMCodeTest T h P j (a t) (n t) (q.gradePhase W y g t) (q.coeff t)) := by
  refine ⟨sqMCodeTest_linear _ _ _ _ _ _ _ _,?_⟩
  apply le_trans (le_of_eq _) he
  exact sum_congr rfl fun i hi => congrArg norm (hr.test hj ht W y (x i) (hu i hi))

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i l j m q B : ℕ} {A : Type}

theorem SqAnGrid_word (hm : 0 < m) (ρ : A → ℤ) (w : Fin q → SqMdDraw A B) :
    |((SqMdEval (SqMdRep ρ m) w:ℤ):ℝ)| ≤ (q:ℝ)*B*m := by
  have he := SqMdEval_int_bound (SqMdRep_bound ρ hm) w
  rw [Fintype.card_fin] at he
  exact_mod_cast he

theorem SqAnTower.grid_label_local (T : SqAnTower) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hj : j < T.J) (hm : 0 < m) (hq : q ≤ T.t) (hB : B ≤ T.t)
    (ρ : A → ℤ) (l : Fin T.L) (w : T.Sample A q B j) :
    |(T.localLabel j m ρ l w:ℝ)| ≤ 3*(m:ℝ)*T.start (T.index j l) := by
  have hp := T.localLabel_pos hj hm ht hF hq hB ρ l w
  have hd : (T.localRatio j l:ℝ)*q*B < T.start (T.index j l) := by
    exact_mod_cast (SqMdStart_words (T.Q_pos T.V) (T.localStep_dvd hj l) ht
      (show 3 ≤ T.localPower j l by have := T.localPower_ge hj l;omega) hq hB)
  have he := mul_le_mul_of_nonneg_left (abs_le.mp (SqAnGrid_word hm ρ w.1.1)).2
    (Nat.cast_nonneg (α:=ℝ) (T.localRatio j l))
  have hu : ((w.1.2 l).val:ℝ) ≤ T.start (T.index j l) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (w.1.2 l).isLt)
  rw [abs_of_pos (by exact_mod_cast hp : (0:ℝ) < (T.localLabel j m ρ l w:ℝ)),
    T.localLabel_eq]
  push_cast
  linarith only [he,mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)]

theorem SqAnTower.grid_label (T : SqAnTower) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hj : j < T.J) (hm : 0 < m) (hq : q ≤ T.t) (hB : B ≤ T.t)
    (ρ : A → ℤ) (w : T.Sample A q B j) (hi : i ≤ T.index j w.2)
    {z : ℤ} (hz : z = (T.ratio i (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w) :
    |(z:ℝ)| ≤ 3*(T.R (T.index j w.2):ℝ)/T.Q i * m := by
  rw [hz,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (T.grid_label_local ht hF hj hm hq hB ρ w.2 w)
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  have hp : (T.Q i:ℝ) ≠ 0 := by exact_mod_cast (T.Q_pos _).ne'
  have he : T.Q i * (T.ratio i (T.index j w.2) * T.start (T.index j w.2)) =
      T.R (T.index j w.2) := by
    rw [← mul_assoc,T.ratio_mul hi,SqAnTower.start_mul (SqAnTower.index_valid hj w.2).le]
  rw [← he,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem SqAnTower.grid_later (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 1000 ≤ T.F) (hp : 0 < P) (hj : j < T.J) (hm : 0 < m)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (ρ : A → ℤ) (w : T.Sample A q B j)
    (hi : i < T.index j w.2)
    {z : ℤ} (hz : z = (T.ratio i (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w) :
    2*(T.window P i:ℝ)*|(z:ℝ)*T.pitch m P i| ≤ 1/(R:ℝ)^1100 ∧
    |(z:ℝ)| *((sqMMaxError R (T.window P i):ℝ)*T.pitch m P i) ≤ 1/(R:ℝ)^1100 := by
  have ht := SqAnGrid_time hr he
  have hl := SqAnTower.index_valid hj w.2
  have h := T.grid_label ht (by omega) hj hm hq hB ρ w hi.le hz
  have hh := T.pitch_pos (Nat.zero_lt_two.trans_le ht) hp hm (hi.trans hl).le
  constructor
  · rw [abs_mul,abs_of_pos hh,mul_left_comm]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (T.grid_negligible hr he hF hp hm hi hl)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (T.grid_error hr he hF hp hm hi hl)

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i j m q B : ℕ} {A : Type}

theorem SqAnGrid_offset {a t o : ℝ} (ha : 1 ≤ a) (ht : 1 ≤ t)
    (ho : |o| ≤ t^2*m) :
    |a*o-m| ≤ 2*t^2*m*a := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  have hh : (1:ℝ) ≤ t^2*a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) ha
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left ho (zero_le_one.trans ha)]

theorem SqAnGrid_offset_decay (hr : 2 ≤ R) (he : T.t = R^1000) :
    4*(T.t:ℝ)^2 * (1/(R:ℝ)^15000) ≤ 1/(R:ℝ)^1100 := by
  have hh : (4:ℝ) ≤ (R:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) _)
  rw [he,Nat.cast_pow,← pow_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (SqAnGrid_cast hr).le (by decide)

theorem SqAnTower.slope_mul (T : SqAnTower) (P : ℕ) (hm : 0 < m)
    (y : Fin (T.N j i)) :
    T.slope P j i * sqMZ y =
      (T.N j i + (y.val:ℝ))*(m:ℝ)*T.pitch m P (T.level j i) := by
  have hn : (T.N j i:ℝ) ≠ 0 := by exact_mod_cast (T.N_pos j i).ne'
  rw [SqAnTower.slope,sqMZ,mul_assoc _ (m:ℝ),T.pitch_mul hm]
  field_simp

theorem SqAnTower.grid_offset (T : SqAnTower) (P : ℕ) (hm : 0 < m)
    (hi : i ≤ T.K) (ρ : A → ℤ) (u : T.SampleAt A q B j i)
    {z : ℤ} (hz : let w := T.atLevel A q B j i u
        z = (T.ratio (T.level j i) (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w) :
    (z:ℝ)*T.pitch m P (T.level j i) - T.slope P j i * sqMZ u.2 =
      ((T.ratio (T.level j i) T.V:ℝ)*(SqMdEval (SqMdRep ρ m) u.1.1:ℤ)-m)*
        T.pitch m P (T.level j i) := by
  let l : Fin T.L := ⟨i,Nat.lt_succ_of_le hi⟩
  have hl := (T.atLevel_values j l u).2.1
  dsimp only at hz
  rw [hl,show T.index j l = T.level j i from rfl,T.ratio_refl,
    Nat.cast_one,one_mul,T.atLevel_label] at hz
  have hn : (T.N j i:ℝ) = (T.start (T.level j i):ℝ)+1 := by simp [SqAnTower.N]
  rw [hz,T.slope_mul P hm,hn]
  push_cast
  change (((m:ℝ)*T.start (T.level j i) + (T.ratio (T.level j i) T.V:ℝ)*
    (SqMdEval (SqMdRep ρ m) u.1.1:ℤ) + (m:ℝ)*u.2.val)*_) - _ = _
  ring

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i j m q B : ℕ} {A X : Type} [AddCommGroup X]
    {δ : ℝ} {μ : SqTrLaw}

theorem SqAnTower.grid_center (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 100 ≤ T.F) (hp : 0 < P) (hj : j < T.J) (hm : 0 < m)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (hi : i ≤ T.K) (ρ : A → ℤ)
    (u : T.SampleAt A q B j i) {z : ℤ} (hz : let w := T.atLevel A q B j i u
        z = (T.ratio (T.level j i) (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w) :
    2*(T.window P (T.level j i):ℝ) *
      |(z:ℝ)*T.pitch m P (T.level j i)-T.slope P j i*sqMZ u.2| ≤ 1/(R:ℝ)^1100 := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have hl := (T.level_lt j hi).trans_le (SqAnTower.end_le hj)
  have hv := T.pitch_pos ht hp hm hl.le
  have ho : |((SqMdEval (SqMdRep ρ m) u.1.1:ℤ):ℝ)| ≤ (T.t:ℝ)^2*m := by
    refine (SqAnGrid_word hm ρ u.1.1).trans ?_
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul_right m (Nat.mul_le_mul hq hB)
  have hu := SqAnGrid_offset (a:=(T.ratio (T.level j i) T.V:ℝ))
    (by exact_mod_cast (show 1 ≤ T.ratio (T.level j i) T.V from T.ratio_pos hl.le))
    (by exact_mod_cast (show 1 ≤ T.t from ht)) ho
  rw [T.grid_offset P hm hi ρ u hz,abs_mul,abs_of_pos hv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hv.le)
    (by positivity)).trans ?_
  calc
    _ = 4*(T.t:ℝ)^2 * ((T.window P (T.level j i):ℝ)*m*T.ratio (T.level j i) T.V*
        T.pitch m P (T.level j i)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (T.grid_mesh hr he hF hp hm hl)
      (by positivity)).trans (SqAnGrid_offset_decay hr he)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem SqAnTower.fiber (T : SqAnTower) [Fintype A]
    (hr : 2 ≤ R) (he : T.t = R^1000) (hL : T.L = R^100)
    (hF : 100 ≤ T.F) (hp : 0 < P) (hj : j < T.J) (hm : 0 < m)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (hi : i ≤ T.K) (ρ : A → ℤ)
    {row : T.Sample A q B j → X} {L : X →+ ℤ}
    {φ : μ.ι → T.Sample A q B j → ℝ}
    {ψ : μ.ι → sqMBackground (Fin q → SqMdDraw A B) T.K (T.N j) → ℝ}
    (hrow : ∀ w, i ≤ w.2.val →
      L (row w) = (T.ratio (T.level j i) (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w)
    (hind : ∀ t ∈ μ.good, ∀ u, φ t (T.atLevel A q B j i u) = ψ t u.1)
    (hδ : 1/(R:ℝ)^1100 ≤ δ) :
    sqMFiber μ (fun w => w.2.val) i R (T.N j i) (T.atLevel A q B j i)
      φ ψ row L (T.pitch m P (T.level j i)) (T.slope P j i) δ (T.window P (T.level j i)) := by
  refine ⟨T.N_pos j i, T.atLevel_index j hi, ?_, hind, ?_, T.grid_fiber_width hr he hF hp hj hi⟩
  · intro p
    have eqn := sqMDisintegrateExact (l:=fun w : T.Sample A q B j => w.2.val)
      (T.atLevel_mean A q B j) (fun _ hl => T.atLevel_index j hl) hL hi p
    exact le_of_eq eqn
  intro u
  exact (T.grid_center hr he hF hp hj hm hq hB hi ρ u
    (hrow _ (T.atLevel_index j hi u).ge)).trans hδ

theorem SqAnTower.later (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 1000 ≤ T.F) (hp : 0 < P) (hj : j < T.J) (hm : 0 < m)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (ρ : A → ℤ)
    {row : T.Sample A q B j → X} {L : X →+ ℤ}
    (hrow : ∀ w, i ≤ w.2.val →
      L (row w) = (T.ratio (T.level j i) (T.index j w.2):ℤ)*T.localLabel j m ρ w.2 w)
    (w : T.Sample A q B j) (hi : i < w.2.val) :
    2*(T.window P (T.level j i):ℝ)*|(L (row w):ℝ)*T.pitch m P (T.level j i)| ≤ 1/(R:ℝ)^1100 ∧
    |(L (row w):ℝ)| * ((sqMMaxError R (T.window P (T.level j i)):ℝ)*
      T.pitch m P (T.level j i)) ≤ 1/(R:ℝ)^1100 :=
  T.grid_later hr he hF hp hj hm hq hB ρ w (Nat.add_lt_add_left hi _) (hrow w hi.le)

end
