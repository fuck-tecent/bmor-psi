import Mathlib
import Conjectures.BenGreen.LinearPerfectLimit

/- Uses the verified Green40Record construction from the verified dependency.
Adapted with residue control for all sufficiently large lengths under Apache License 2.0.
Source module Conjectures.BenGreen.LinearPerfectLimit, official Goldbach repository.
Original proof by @Norm90732, copyright 2026 Guillaume Baud and the Left to Solve contributors.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green40.green_40.f_eq_one_for_all.lean
SPDX-License-Identifier: Apache-2.0, see LICENSE.
The Formal Conjectures Authors supplied the original problem definitions. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset Green40 Green40Research Green40HoleShadow Green40Shared Green40Record.RFSpread

/- Adapted from Green40Record.RFSpread.size_data by Norm90732 and contributors.
The choice now works for every head dimension above an explicit threshold. -/
private lemma chooseHead40 {j n q : ℕ} (jp : 1 ≤ j) (np : 1 ≤ n) (qp : 1 ≤ q)
    (L : ℕ) : ∀ᶠ h : ℕ in atTop, ∃ d : ℕ, L ≤ d ∧ 0 < d ∧
      (n+1)*(q*2^h) ≤ n*d.choose j ∧
      (n*d)^j ≤ (n+2)^j*(j.factorial*(q*2^h)) ∧ d.choose j ≤ 3^j*(q*2^h) := by
  let l := L+n*(j+3)+2
  filter_upwards [Filter.eventually_ge_atTop (l^j)] with h hl
  let A := j.factorial*(q*2^h)
  have big : l^j < A := by
    calc
      l^j ≤ h := hl
      _ < 2^h := Nat.lt_two_pow_self (n := h)
      _ ≤ q*2^h := Nat.le_mul_of_pos_left _ qp
      _ ≤ A := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  clear hl
  have poss : ∃ x : ℕ, A ≤ x^j := ⟨A,Nat.le_self_pow (by omega) _⟩
  let m := Nat.find poss
  have lo : A ≤ m^j := Nat.find_spec poss
  have lm : l < m := lt_of_not_ge fun le => big.not_ge (lo.trans (Nat.pow_le_pow_left le _))
  have hi : (m-1)^j ≤ A :=
    (lt_of_not_ge (Nat.find_min poss (show m-1 < m by omega))).le
  let d := m + m/n + j + 1
  have pos : 0 < d := by unfold d;generalize m / n = z;omega
  have a : n*(d+1-j) ≥ (n+1)*m := by
    have t := Nat.mod_add_div m n
    have z := Nat.mod_lt m np
    rw [show d+1-j=m+m/n+2 by unfold d;generalize m / n = z;omega,mul_add,mul_add,add_mul]
    omega
  have b : n*d ≤ (n+2)*(m-1) := by
    have t := Nat.div_mul_le_self m n
    rw [mul_comm (m/n)] at t
    have le : n*j+3*n+2 ≤ m := by unfold l at lm;nlinarith
    have p : m-1+1=m := by omega
    apply Nat.le_of_add_le_add_right (b:=n+2)
    rw [←mul_add_one (n+2) (m-1),p]
    unfold d
    nlinarith
  have price : (n*d)^j ≤ (n+2)^j*A :=
    (Nat.pow_le_pow_left b j).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ hi)
  have fac := Nat.pow_sub_le_descFactorial d j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at fac
  have upper := Nat.descFactorial_le_pow d j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at upper
  have hL : L ≤ d := by
    unfold l at lm
    unfold d
    generalize m / n = z
    omega
  refine ⟨d,hL,pos,?_,price,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < j.factorial*n^(j-1) by positivity)
    calc
      _ = (n+1)*n^(j-1)*A := by unfold A;ring
      _ ≤ (n+1)^j*A := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n ≤ n+1 by omega) (j-1))).trans_eq
          (by rw [←pow_succ',Nat.sub_add_cancel jp])
      _ ≤ (n+1)^j*m^j := Nat.mul_le_mul_left _ lo
      _ ≤ n^j*(d+1-j)^j := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left a j
      _ ≤ n^j*(j.factorial*d.choose j) := Nat.mul_le_mul_left _ fac
      _ = _ := by rw [show n^j=n^(j-1)*n by rw [←pow_succ,Nat.sub_add_cancel jp]];ring
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n^j*j.factorial by positivity)
    calc
      _ ≤ (n*d)^j := by rw [mul_assoc,mul_pow]; exact Nat.mul_le_mul_left _ upper
      _ ≤ (3*n)^j*A := price.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by unfold A;rw [mul_pow];ring


private lemma almostField40 {j n d a h r : ℕ} (K Y : Type)
    [Field K] [Module (ZMod 2) K] [Fintype K]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (order : Fintype.card K = 2^a) (size : Fintype.card Y = 2^h) (hr : Nat.ModEq j (a+h) r)
    (jp : 1 ≤ j) (np : 1 ≤ n) (dp : 0 < d)
    (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (field : 2*n^3*3^j ≤ Fintype.card K)
    (long : 4*n^2*(3^j)^2*j^2*Fintype.card K ≤ d)
    (lo : (n+1)*(Fintype.card K*Fintype.card Y) ≤ n*d.choose j)
    (price : (n*d)^j ≤ (n+2)^j*(j.factorial*(Fintype.card K*Fintype.card Y)))
    (lim : d.choose j ≤ 3^j*(Fintype.card K*Fintype.card Y)) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → H) (e : ℕ),
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card H ∧ Fintype.card H ≤ (Fintype.card I)^j ∧
      (n*Fintype.card I)^j ≤ (n+2)^j*(j.factorial*Fintype.card H) ∧
      Fintype.card H = 2^e ∧ Nat.ModEq j e r := by
  obtain ⟨w, good⟩ := place_bound K Y jp np dp large big field long lo lim
  have small := (gain_le np lo).1.trans (Nat.choose_le_pow d j)
  have split : Fintype.card (Y × Ambient K Y j) =
      Fintype.card K * Fintype.card Y * (Fintype.card K ^ (2*Fintype.card Y))^j := by
    rw [Fintype.card_prod, card_ambient K Y jp, ← pow_mul, mul_comm (2*Fintype.card Y) j,
      pow_succ]
    ring
  have cols : Fintype.card (Fin d × (Fin (2*Fintype.card Y) → K)) =
      d * Fintype.card K ^ (2*Fintype.card Y) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  refine ⟨Fin d × (Fin (2*Fintype.card Y) → K), inferInstance,
    Y × Ambient K Y j, inferInstance, inferInstance, inferInstance, w,
    a+h + (a*(2*Fintype.card Y))*j, ?_, ?_, ?_, ?_, ?_⟩
  · convert! good using 5
    congr 2
    apply Subsingleton.elim
  · rw [split, cols, mul_pow d]
    exact Nat.mul_le_mul_right _ small
  · rw [split, cols, ← mul_assoc n, mul_pow (n*d)]
    exact (Nat.mul_le_mul_right _ price).trans_eq (by ring)
  · rw [split, order, size]
    simp only [pow_add, pow_mul]
  · exact Nat.add_mul_modulus_modEq_iff.mpr hr

private lemma almost40 {j n : ℕ} (jp : 1 ≤ j) (np : 1 ≤ n) (r : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (H : Type) (_ : AddCommGroup H)
      (_ : Module (ZMod 2) H) (_ : Fintype H) (w : I → H) (e : ℕ),
      n*(shell w j)ᶜ.card ≤ 2*Fintype.card H ∧ Fintype.card H ≤ (Fintype.card I)^j ∧
      (n*Fintype.card I)^j ≤ (n+2)^j*(j.factorial*Fintype.card H) ∧
      Fintype.card H = 2^e ∧ Nat.ModEq j e r := by
  obtain ⟨a, apos, large, field, big⟩ := choose_field j n
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1
    (chooseHead40 jp np (by positivity : 0 < (2:ℕ)^a) (4*n^2*(3^j)^2*j^2*2^a))
  let h := j*(L+a)+r-a
  have room : L+a ≤ j*(L+a) := Nat.le_mul_of_pos_left _ jp
  have hlarge : L ≤ h := by unfold h; omega
  have hr : Nat.ModEq j (a+h) r := by
    rw [show a+h = j*(L+a)+r by unfold h; omega]
    exact Nat.ModEq.modulus_mul_add
  obtain ⟨d, long, dp, lo, price, lim⟩ := hL h hlarge
  let Y := Fin h → ZMod 2
  let K := GaloisField 2 a
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card Y = 2^h := by simp [Y, ZMod.card]
  have order : Fintype.card K = 2^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a apos
  exact almostField40 K Y order size hr jp np dp (large.trans order.ge)
    (big.trans order.ge) (field.trans order.ge) (by rw [order]; exact long)
    (by rw [order, size]; exact lo) (by rw [order, size]; exact price)
    (by rw [order, size]; exact lim)



private lemma fillDim40 {j m e : ℕ} {H I : Type} [Fintype I] [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] {u : I → H}
    (jp : 1 ≤ j) (mp : 1 ≤ m)
    (small : (4*m^2*j)^j*(shell u j)ᶜ.card ≤ (Fintype.card I)^j)
    (he : Fintype.card H = 2^e) :
    ∃ x s : ℕ, ∃ w : Fin x → Fin s → ZMod 2, ExactCover j w ∧
      (m*x)^j*Fintype.card H ≤ ((m+1)*Fintype.card I)^j*2^s ∧ Nat.ModEq j s e := by
  by_cases hn : (shell u j)ᶜ = ∅
  · have hall : ExactCover j u := by
      apply (exact_shell ..).mpr
      intro y
      by_contra h
      exact notMem_empty y (hn ▸ mem_compl.mpr h)
    obtain ⟨s,w,cv,dim⟩ := Green40PairDrop.finite_tag hall
    refine ⟨_,s,w,cv,?_,?_⟩
    · rw [dim]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
    · have hs : s = e := Nat.pow_right_injective (by decide : 2 ≤ 2) (dim.trans he)
      rw [hs]
  obtain ⟨a,room,budget⟩ :=
    dyadic_room jp (card_pos.mpr (nonempty_iff_ne_empty.mpr hn)) small
  obtain ⟨q,x,s,w,_,cap,dim,cv⟩ := Green40Record.RFTail.fill_tail jp room
  refine ⟨x,s,w,cv,?_,?_⟩
  · have hle : m*(j*2^a) ≤ Fintype.card I :=
      (Nat.mul_le_mul_right _ (show m ≤ 2*m^2 by nlinarith)).trans budget
    have size : m*x ≤ (m+1)*Fintype.card I*q := by
      apply (Nat.mul_le_mul_left _ cap).trans
      rw [←mul_assoc,mul_add,add_mul m 1,one_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hle _)
    rw [dim]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)).trans_eq
      (by rw [mul_pow _ q]; ring)
  · have hd : q ∣ 2^s := by
      rw [dim]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j ≠ 0)) _
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rw [he,hv,←pow_mul,←pow_add] at dim
    have hs : s = e + v*j := Nat.pow_right_injective (by decide : 2 ≤ 2) dim
    rw [hs]
    exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl e)).symm

private lemma residueTemplate40 {j m : ℕ} (jp : 1 ≤ j) (mp : 1 ≤ m) (r : ℕ) :
    ∃ x s : ℕ, ∃ w : Fin x → Fin s → ZMod 2, ExactCover j w ∧
      (m*x)^j ≤ (m+5)^j*(j.factorial*2^s) ∧ Nat.ModEq j s r := by
  let n := m+2*(4*m^2*j)^j
  have mn : m ≤ n := by unfold n; omega
  obtain ⟨I,A,H,L,M,P,w,e,miss,vol,price,dim,hr⟩ := almost40 jp (mp.trans mn) r
  have room : (4*m^2*j)^j*(shell w j)ᶜ.card ≤ (Fintype.card I)^j := by
    apply le_trans _ vol
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2*(4*m^2*j)^j ≤ n by unfold n; omega)).trans miss
  obtain ⟨x,s,z,cv,lim,hse⟩ := fillDim40 jp mp room dim
  exact ⟨x,s,z,cv,exact_price mp mn Fintype.card_pos price lim,hse.trans hr⟩


private lemma padCover40 {r : ℕ} {I J G : Type} [AddCommMonoid G]
    {u : I → G} (hu : ExactCover r u) (e : I ↪ J) :
    ExactCover r (Function.extend e u (fun _ => 0)) := by
  intro g
  obtain ⟨pick, h⟩ := hu g
  refine ⟨pick.trans e, ?_⟩
  calc
    _ = ∑ i, u (pick i) := Finset.sum_congr rfl fun i _ =>
      e.injective.extend_apply u (fun _ => 0) (pick i)
    _ = g := h

private lemma padLift40 {j x s n b : ℕ} {w : Fin x → Fin s → ZMod 2}
    (jp : 1 ≤ j) (hc : ExactCover j w)
    (hp : x^j ≤ 2*(j.factorial*2^s)) (hb : s + j*(x+1) ≤ b)
    (hr : Nat.ModEq j s b) (lo : 2*(j.factorial*2^b) ≤ n^j)
    (hi : n^j < 2*(j.factorial*2^(b+1))) (hn : (n+j)^j ≤ 2*n^j) :
    minDensity n j ≤ 8 := by
  obtain ⟨m, he⟩ := hr.dvd'
  have hbm : b = s + j*m := by omega
  have hmx : x+1 ≤ m :=
    Nat.le_of_mul_le_mul_left (by omega : j*(x+1) ≤ j*m) jp
  have hm : m ≠ 0 := by omega
  have hx : x ≤ 2^m := (Nat.le_of_lt hmx).trans (Nat.lt_two_pow_self (n := m)).le
  have hpow : (2:ℕ)^s * (2^m)^j = 2^b := by
    rw [← pow_mul, Nat.mul_comm m j, ← pow_add, ← hbm]
  have hlen : x*2^m ≤ n := by
    apply (Nat.pow_le_pow_iff_left (show j ≠ 0 by omega)).mp
    calc
      _ = x^j * (2^m)^j := mul_pow _ _ _
      _ ≤ 2*(j.factorial*2^s)*(2^m)^j := Nat.mul_le_mul_right _ hp
      _ = 2*(j.factorial*2^b) := by rw [mul_assoc, mul_assoc j.factorial, hpow]
      _ ≤ n^j := lo
  let F := GaloisField 2 m
  let _ : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2^m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  have haddr : Fintype.card (Fin x) ≤ Fintype.card F := by
    rw [Fintype.card_fin, hF]
    exact hx
  have hpad : Fintype.card (Fin x × F) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hF]
    exact hlen
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le haddr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hpad
  have hu := padCover40 (lifted_cover w a a.injective hc) e
  have hcard : Nat.card ((Fin s → ZMod 2) × (Fin j → F)) = 2^b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, hF]
    exact hpow
  have htop : (n+j)^j ≤ 8*(j.factorial*2^b) := by
    calc
      _ ≤ 2*n^j := hn
      _ ≤ 2*(2*(j.factorial*2^(b+1))) := Nat.mul_le_mul_left _ hi.le
      _ = _ := by rw [pow_succ]; ring
  have hden := finite_density_bound hu
  rw [hcard] at hden
  refine hden.trans ?_
  rw [← ENNReal.ofReal_ofNat 8]
  apply ENNReal.ofReal_le_ofReal
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  apply (div_le_iff₀ (by positivity)).mpr
  have ch : (((n+j)^j : ℕ) : ℝ) ≤ ((8*(j.factorial*2^b) : ℕ) : ℝ) :=
    Nat.cast_le.mpr htop
  push_cast at ch ⊢
  exact ch



private lemma powers40 (c j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n+c)^j ≤ 2*n^j := by
  have ht : Tendsto (fun m : ℕ => (c:ℝ)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => (1+(c:ℝ)/(m:ℝ))^j) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow] using ((tendsto_const_nhds (x := (1:ℝ))).add ht).pow j
  filter_upwards [eventually_ge_atTop 1, hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with n hn he
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h' : (1+(c:ℝ)/n)^j ≤ 2 := le_of_lt he
  rw [show 1+(c:ℝ)/n = (n+c)/n by field_simp,div_pow,div_le_iff₀ (by positivity)] at h'
  exact_mod_cast h'

private lemma threshold40 (j n D : ℕ) (hd : 2*(j.factorial*2^D) ≤ n^j) :
    ∃ b : ℕ, D ≤ b ∧ 2*(j.factorial*2^b) ≤ n^j ∧ n^j < 2*(j.factorial*2^(b+1)) := by
  have hp : ∃ u : ℕ, n^j < 2*(j.factorial*2^u) := by
    refine ⟨n^j,(Nat.lt_two_pow_self).trans_le ?_⟩
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hm := Nat.find_spec hp
  have hl : D < Nat.find hp := by
    by_contra! he
    exact hm.not_ge ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) he))).trans hd)
  refine ⟨Nat.find hp - 1, by omega, le_of_not_gt (Nat.find_min hp (by omega)),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hp)]
  exact hm

private lemma upper40 {j : ℕ} (jp : 1 ≤ j) :
    limsup (fun n => minDensity n j) atTop ≤ 8 := by
  obtain ⟨m,mp,mh⟩ := ((eventually_ge_atTop 1).and (powers40 5 j)).exists
  have ex (r : Fin j) : ∃ x s : ℕ, ∃ w : Fin x → Fin s → ZMod 2,
      ExactCover j w ∧ x^j ≤ 2*(j.factorial*2^s) ∧ Nat.ModEq j s r.val := by
    obtain ⟨x,s,w,cv,hp,hr⟩ := residueTemplate40 jp mp r.val
    refine ⟨x,s,w,cv,?_,hr⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < m by omega) j)
    rw [←mul_pow]
    exact hp.trans ((Nat.mul_le_mul_right _ mh).trans_eq (by ring))
  choose x s w cv hp hr using ex
  let D := Finset.univ.sup (fun r : Fin j => s r + j*(x r+1))
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (2*(j.factorial*2^D)), powers40 j j] with n hn hpow
  obtain ⟨b,hd,lo,hi⟩ := threshold40 j n D (hn.trans (Nat.le_self_pow (by omega) _))
  let r : Fin j := ⟨Nat.mod b j, Nat.mod_lt _ jp⟩
  have hle : s r + j*(x r+1) ≤ D :=
    Finset.le_sup (f := fun i : Fin j => s i + j*(x i+1)) (Finset.mem_univ r)
  have hrb : Nat.ModEq j r.val b := Nat.mod_mod _ _
  exact padLift40 jp (cv r) (hp r) (hle.trans hd) ((hr r).trans hrb) lo hi hpow

private lemma boundedUpper40 :
    ¬ Tendsto (fun j => limsup (fun n => minDensity n j) atTop) atTop (𝓝 ⊤) := by
  intro h
  have h8 : (8 : ENNReal) < ⊤ := by finiteness
  obtain ⟨r,hr,ht⟩ := ((eventually_ge_atTop 1).and (h.eventually (lt_mem_nhds h8))).exists
  exact (not_lt_of_ge (upper40 hr)) ht

end


theorem Conjectures.Cuts.Refute4eff45d23d741a125233fa89 : ¬ (by
  classical
  exact
    let D := fun r n : ℕ => let B := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun x => (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ r)
    ⨅ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (_ : ∀ x : Fin n → ZMod 2, ∃ y ∈ V, ∃ b ∈ B, y+b=x), (Nat.card V : ENNReal)*B.card / 2^n
    Filter.Tendsto (fun r => Filter.limsup (D r) Filter.atTop) Filter.atTop (nhds ⊤)) := by
  classical
  intro h
  apply boundedUpper40
  simp_rw [Green40Bridge.minDensity_eq]
  exact h
