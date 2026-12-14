import Conjectures.Goldbach.Ogp02GowersLong.Geometry

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {G : Type}

def aligned (L : List (ℕ × G)) (P : ℕ → Prop) (f : ℕ → ℝ) (a : ℕ) : Prop :=
  Good L P a ∧ ∃ r : ℤ, walk L f a = r

theorem squeeze {l A : ℕ} {D e ψ : ℝ} (f : ℕ → ℝ) (j : ℕ → ℤ) (P : ℕ → Prop)
    (hd : 16 ≤ D) (hl : (l:ℝ) ≤ D) (hm : (2:ℝ)^l ≤ D)
    (hA : D^rankCost l ≤ A) (he : 0 ≤ e) (he' : (smallScale l A)^6 * e < 1/2)
    (hb : ∀ a : ℕ, P a → a.Prime ∧ A ≤ a ∧ a < 2*A)
    (hc : ∀ b : ℕ, P b → |f b - ((j b:ℝ) / b + ψ * recip b)| ≤ e)
    (L : List (ℕ × G)) (hL : L.length = l) (hs : steps A D false L)
    (h₁ : many A D (aligned L P f))
    (M : List (ℕ × G)) (hM : M.length = l) (hw : steps A D true M)
    (h₂ : ∃ a, aligned M P f a) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^rankCost l ∧
      many A D (fun a => P a ∧ near (q * f a) ((D^rankCost l)^4 * e)) := by
  let R := D^rankCost l
  let J := smallScale l A
  obtain ⟨hk₁,hk₂,hk₃,hk₄⟩ := rank_facts (l:=l) hd
  have hR : 2 ≤ R := le_trans (by linarith) hk₄
  have hR' : 0 < R := by linarith
  have ha : (2:ℝ) ≤ A := hR.trans hA
  have ha' : 0 < A := by exact_mod_cast (show (0:ℝ) < A by linarith)
  have hd₀ : 0 < D := by linarith
  obtain ⟨hJ,hAJ,hB,hC,hU⟩ := scale_facts (l:=l) ha
  have hJ' : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hRJ : R ≤ J := hA.trans hAJ
  have hM' : (2:ℝ)^l ≤ J := hm.trans (hk₄.trans hRJ)
  have hden (S : List (ℕ × G)) (hS : S.length = l) (a : ℕ) (h : Good S P a) :
      (denD S a:ℝ) ≤ J := by
    have h' := denD_bound S (hb _ h.top).2.2.le
    rw [hS] at h'
    exact le_trans (by exact_mod_cast h') hB
  let E := J * (2^l * e)
  have hn (a : ℕ) (h : aligned L P f a) :
      near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) E := by
    have h' := near_num (hb a h.1.origin).1.pos j (h.1.mono hc) h.2
    rw [hL] at h'
    exact h'.mono (mul_le_mul_of_nonneg_right (hden L hL a h.1) (by positivity))
  have hp : numPoly L ≠ 0 := num_nonzero L (fun u h => (hs u h).1)
  have ht : tame (numPoly L) (D^4) (2^l) := by
    have h' := num_tame L hd (by rwa [hL]) (fun u h => by simpa using (hs u h).2.2)
    rwa [hL] at h'
  have hdeg : (numPoly L).natDegree ≤ 2^l := by
    rw [← hL]
    exact (poly_degree L).2
  have hd₄ : 16 ≤ D^4 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨q,hq,hqR,p,hp'⟩ := poly_return hd₄ (hk₁.trans hA) (Nat.one_le_pow _ _ (by decide)) hp hdeg ht
    (h₁.weaken hd₀ (le_self_pow₀ (by linarith) (by norm_num)) (fun _ h => h))
    (fun a h => (hb a h.1.origin).2) (by unfold E; positivity) hn
  have hq' : (q:ℝ) ≤ R := hqR.trans hk₂
  have hψ : |q*ψ-p| ≤ (A:ℝ)*R*(q*(2^l*e)) := by
    obtain ⟨a,h⟩ := h₂
    have hpos := (hb a h.1.origin).1.pos
    have htop := (hb _ h.1.top).2.2.le
    have hr := recip_wide hw (by linarith) hpos ha' htop (show (2*D)^(M.length+1) ≤ R by
      rw [hM]; exact hk₃)
    have hs' : |(((numPoly M).eval (a:ℤ) : ℤ):ℝ)| * |q*ψ-p| < 1/2 := by
      have h₀ := num_eval_bound M htop
      rw [hM] at h₀
      have hleft := h₀.trans hC
      have hmid : |q*ψ-p| ≤ J * (J * (J * e)) := by
        refine hp'.trans ?_
        unfold E
        exact mul_le_mul hU (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM' he) hJ'.le) (by positivity) hJ'.le
      refine lt_of_le_of_lt (mul_le_mul hleft hmid (abs_nonneg _) hJ'.le) ?_
      refine lt_of_le_of_lt (b:=J^6 * e) ?_ he'
      rw [show J * (J * (J * (J*e))) = J^4*e by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ (by decide)) he
    have h' := sharpen (q:=q) (p:=p) hpos hR'.le hr hs'
      (near_num hpos j (h.1.mono hc) h.2)
    rwa [hM] at h'
  refine ⟨q,hq,hq',h₁.weaken hd₀ le_rfl ?_⟩
  intro a h
  obtain ⟨hprim,ha₁,_⟩ := hb a h.1.origin
  refine ⟨h.1.origin,?_⟩
  refine prime_recover (L:=L) (f:=fun b => q * f b) (e:=R^4*e) hprim ha₁
    (fun u m => (hs u m).1)
    (h.1.mono fun b h => (hb b h).2.2) (fun b => (q:ℤ)*j b+p) ?_ ?_ ?_
  · exact h.1.mono fun b hg =>
      recenter ha' (hb b hg).2.1 hR he (hm.trans hk₄) hq' hψ (hc b hg)
  · obtain ⟨z,hz⟩ := h.2
    exact ⟨(q:ℤ)*z,by rw [walk_mul,hz,Int.cast_mul,Int.cast_natCast]⟩
  · rw [hL]
    have hbound : (denD L a:ℝ)*(2^l*(R^4*e)) ≤ J*(J*(J^4*e)) := by
      have := hden L hL a h.1
      gcongr
    refine hbound.trans_lt ?_
    rw [show J*(J*(J^4*e)) = J^6*e by ring]
    exact he'.trans (by norm_num)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def character (k x : ZMod N) : ℂ := ZMod.stdAddChar (k*x)

def fraction (k : ZMod N) : ℝ := (k.val:ℝ)/N

theorem character_norm (k x : ZMod N) : ‖character k x‖ = 1 :=
  AddChar.norm_apply _ _

theorem character_add (k x y : ZMod N) :
    character k (x+y) = character k x * character k y := by
  rw [character,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem character_sub (k l x : ZMod N) :
    character (k-l) x = character k x * star (character l x) := by
  rw [character,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
    character,character,Complex.star_def]

theorem character_orthogonal {k : ZMod N} (hk : k ≠ 0) : (𝔼 x, character k x) = 0 := by
  rw [expect_eq_sum_div_card]
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hk)
  simp only [AddChar.mulShift_apply] at h
  rw [show ∑ x, character k x = 0 from h,zero_div]

theorem fraction_walk {G : Type} (L : List (ℕ × G)) (k : ℕ → ZMod N) (a : ℕ)
    (hz : walk L k a = 0) : ∃ z : ℤ, walk L (fun b => fraction (k b)) a = z := by
  let j : ℕ → ℤ := fun b => (k b).val
  have h₁ (u : ℕ) : ((walk L j u : ℤ):ZMod N) = walk L k u := by
    clear hz
    induction L generalizing u with
    | nil => simp [walk,j]
    | cons v L ih => rw [walk,walk,Int.cast_sub,ih,ih]
  have h₂ (u : ℕ) : walk L (fun b => fraction (k b)) u = ((walk L j u:ℤ):ℝ) / N := by
    clear hz h₁
    induction L generalizing u with
    | nil => simp [walk,j,fraction]
    | cons v L ih => rw [walk,walk,ih,ih,Int.cast_sub,sub_div]
  have h := (h₁ a).trans hz
  obtain ⟨z,hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨z,by rw [h₂,hz',Int.cast_mul,Int.cast_natCast]; field_simp⟩

def wave (P : ℕ → Prop) (k : ℕ → ZMod N) (a : ℕ) (x : ZMod N) :=
  if P a then character (k a) x else 0

theorem wave_support {A : ℕ} {P : ℕ → Prop} (k : ℕ → ZMod N)
    (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) : boxSupport A (wave P k) := by
  constructor
  · intro a x
    unfold wave
    split <;> simp [character_norm]
  · intro a ha x
    exact ite_eq_right (fun h => by have := hp a h; omega)

theorem wave_good {P : ℕ → Prop} {k : ℕ → ZMod N} {L : List (ℕ × ZMod N)} {a : ℕ}
    {x : ZMod N} (h : chain L (wave P k) a x ≠ 0) : Good L P a := by
  induction L generalizing a x with
  | nil =>
    change P a
    by_contra hn
    simp [chain,wave,hn] at h
  | cons u L ih =>
    rw [chain,diff] at h
    exact ⟨ih (left_ne_zero_of_mul h),ih (fun hz => by rw [hz,star_zero,mul_zero] at h; contradiction)⟩

theorem wave_shift (P : ℕ → Prop) (k : ℕ → ZMod N) (L : List (ℕ × ZMod N)) (a : ℕ)
    (x y : ZMod N) : chain L (wave P k) a (x+y) =
      chain L (wave P k) a x * character (walk L k a) y := by
  induction L generalizing a x with
  | nil =>
    simp only [chain,wave,walk,character_add]
    split <;> simp
  | cons u L ih =>
    simp only [chain,diff,walk,character_sub]
    rw [add_right_comm x y u.2,ih,ih,star_mul]
    ring

theorem wave_mean {P : ℕ → Prop} {k : ℕ → ZMod N} {L : List (ℕ × ZMod N)} {a : ℕ}
    (h : (𝔼 x, chain L (wave P k) a x) ≠ 0) :
    aligned L P (fun b => fraction (k b)) a := by
  have hw (x : ZMod N) : chain L (wave P k) a x =
      chain L (wave P k) a 0 * character (walk L k a) x := by
    simpa only [zero_add] using wave_shift P k L a 0 x
  rw [expect_congr (s:=univ) rfl (fun x _ => hw x)] at h
  rw [← mul_expect] at h
  refine ⟨wave_good (left_ne_zero_of_mul h),fraction_walk L k a ?_⟩
  by_contra hn
  exact right_ne_zero_of_mul h (character_orthogonal hn)

theorem alignment {l A : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ} {P : ℕ → Prop}
    (k : ℕ → ZMod N) (hV : Lines (ZMod N) l V) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (hd : 16 ≤ D) (ha : D^(4^l) ≤ A)
    (h : 1/D ≤ size A (fun a x => V a x * wave P k a x)) (wide : Bool) :
    ∃ L : List (ℕ × ZMod N), L.length = l ∧ steps A (D^(4^l)) wide L ∧
      many A (D^(4^l)) (aligned L P (fun a => fraction (k a))) := by
  have hw := wave_support k hp
  obtain ⟨L,hL,hS,hc⟩ := eliminate hV wide hd ha hw h
  refine ⟨L,hL,hS,hc.trans (expect_le_expect ?_)⟩
  intro a _
  by_cases hz : (𝔼 x, chain L (wave P k) a x) = 0
  · rw [hz,norm_zero]
    split <;> norm_num
  · rw [ite_eq_left (wave_mean hz)]
    exact av_one (fun x _ => (hw.chain L).1 _ _)

theorem squeeze_character {l A : ℕ} {V : ℕ → ZMod N → ℂ}
    {D ψ e : ℝ} {P : ℕ → Prop} (k : ℕ → ZMod N) (j : ℕ → ℤ)
    (hV : Lines (ZMod N) l V) (hb : ∀ a, P a → a.Prime ∧ A ≤ a ∧ a < 2*A)
    (hd : 16 ≤ D) (hl : (l:ℝ) ≤ D) (hm : (2:ℝ)^l ≤ D)
    (ha : (D^(4^l))^rankCost l ≤ A) (he : 0 ≤ e) (he' : (smallScale l A)^6*e < 1/2)
    (hc : ∀ b, P b → |fraction (k b) - ((j b:ℝ)/b + ψ*recip b)| ≤ e)
    (h : 1/D ≤ size A (fun a x => V a x * wave P k a x)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (D^(4^l))^rankCost l ∧
      many A (D^(4^l)) (fun a => P a ∧ near (q*fraction (k a)) (((D^(4^l))^rankCost l)^4*e)) := by
  have h₀ : D ≤ D^(4^l) := le_self_pow₀ (by linarith) (by positivity)
  have h₁ := hd.trans h₀
  have ha' := (rank_facts (l:=l) h₁).2.2.2.trans ha
  have hp : ∀ a, P a → A ≤ a ∧ a < 2*A := fun a h => (hb a h).2
  obtain ⟨L,hL,hs,h₁'⟩ := alignment k hV hp hd ha' h false
  obtain ⟨M,hM,hw,h₂⟩ := alignment k hV hp hd ha' h true
  exact squeeze _ j P h₁ (hl.trans h₀) (hm.trans h₀) ha he he' hb hc L hL hs h₁'
    M hM hw (h₂.exists_pt (by linarith))

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def mild {N : ℕ} (a : ℕ) (κ : ℝ) (w : ZMod N → ℂ) : Prop :=
  ∀ x, ‖w (x+a) - w x‖ ≤ κ

def shortAv {N : ℕ} (H : ℕ) (w : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 t ∈ range H, w (x+t)

def highPart {N : ℕ} (H : ℕ) (w : ZMod N → ℂ) (x : ZMod N) :=
  (w x - shortAv H w x) / 2

omit [NeZero N] in
theorem mild.repeat {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (x : ZMod N) (t : ℕ) :
    ‖w (x+↑(a*t:ℕ)) - w x‖ ≤ t * κ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.cast_add,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*κ)]
    have h₁ := h (x+↑(a*n:ℕ))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w (x+↑(a*n:ℕ))) _).trans
    exact add_le_add h₁ ih

omit [NeZero N] in
theorem mild.multiple {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) {t : ℕ} (ht : a ∣ t) (x : ZMod N) :
    ‖w (x+t) - w x‖ ≤ t * κ := by
  by_cases ha : a = 0
  · simp [ha] at ht
    simp [ht]
  obtain ⟨n,rfl⟩ := ht
  exact (h.repeat x n).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero ha)) hκ)

omit [NeZero N] in
theorem mild.residue {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (x : ZMod N) (t : ℕ) :
    ‖w (x+t) - w (x+↑(Nat.mod t a : ℕ))‖ ≤ ((t/a : ℕ):ℝ) * κ := by
  have h' := h.repeat (x+↑(Nat.mod t a:ℕ)) (t/a)
  have he : Nat.mod t a + a * (t/a) = t := Nat.mod_add_div t a
  rwa [add_assoc,← Nat.cast_add,he] at h'

omit [NeZero N] in
theorem mild.short {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w) {H : ℕ}
    (hh : 0 < H) : mild a κ (shortAv H w) := by
  intro x
  unfold shortAv
  rw [← expect_sub_distrib]
  refine av_le (nonempty_range_iff.mpr hh.ne') ?_
  intro t _
  rw [add_right_comm]
  exact h _

omit [NeZero N] in
theorem mild.high {a : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w) {H : ℕ}
    (hh : 0 < H) : mild a κ (highPart H w) := by
  intro x
  unfold highPart
  rw [← sub_div,sub_sub_sub_comm,norm_div]
  norm_num
  linarith [norm_sub_le (w (x+a)-w x) (shortAv H w (x+a)-shortAv H w x),
    h x,h.short hh x]

omit [NeZero N] in
theorem high_bound {w : ZMod N → ℂ} (h : ∀ x, ‖w x‖ ≤ 1) (H : ℕ) (x : ZMod N) :
    ‖highPart H w x‖ ≤ 1 := by
  have h' : ‖shortAv H w x‖ ≤ 1 := av_one (fun _ _ => h _)
  rw [highPart,norm_div]
  norm_num
  linarith [norm_sub_le (w x) (shortAv H w x),h x]

theorem product_error {x y z t : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*z - y*t‖ ≤ ‖x-y‖ + ‖z-t‖ := by
  rw [show x*z-y*t = (x-y)*z + y*(z-t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hz)
    (mul_le_of_le_one_left (norm_nonneg _) hy)

theorem residue_avg {a L : ℕ} (ha : 0 < a) (hL : Nat.Coprime a L) (z : ℕ) (f : ℕ → ℂ) :
    (𝔼 j ∈ range a, f (Nat.mod (j*L+z) a)) = 𝔼 j ∈ range a, f j := by
  let t := fun j : ℕ => Nat.mod (j*L+z) a
  have ht (j) : t j < a := Nat.mod_lt _ ha
  have h_inj (i j : ℕ) (hi : i < a) (hj : j < a) (he : t i = t j) : i = j := by
    have h : i*L+z ≡ j*L+z [MOD a] := he
    exact ((h.add_right_cancel' z).cancel_right_of_coprime hL).eq_of_lt_of_lt hi hj
  let p : Fin a → Fin a := fun j => ⟨t j,ht _⟩
  have hp : Function.Injective p := by
    intro i j h
    exact Fin.ext (h_inj i j i.isLt j.isLt (congrArg Fin.val h))
  refine expect_bij (fun j _ => t j) (fun j _ => mem_range.mpr (ht _))
    (fun _ _ => rfl) (fun i hi j hj => h_inj i j (mem_range.mp hi) (mem_range.mp hj)) ?_
  intro j hj
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hp ⟨j,mem_range.mp hj⟩
  exact ⟨i,mem_range.mpr i.isLt,congrArg Fin.val hi⟩

omit [NeZero N] in
theorem mild.arithmetic {a L H z : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) (ha : 0 < a) (hL : Nat.Coprime a L) (hz : z ≤ H) (x : ZMod N) :
    ‖(𝔼 j ∈ range a, w (x+↑(j*L:ℕ)+z)) - (𝔼 j ∈ range a, w (x+j))‖ ≤
      ((L:ℝ)+H/a)*κ := by
  rw [← residue_avg ha hL z (fun j => w (x+j)),← expect_sub_distrib]
  refine av_le (nonempty_range_iff.mpr ha.ne') (fun j hj => ?_)
  rw [add_assoc,← Nat.cast_add]
  refine (h.residue x (j*L+z)).trans (mul_le_mul_of_nonneg_right ?_ hκ)
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (L:ℝ)]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right L (mem_range.mp hj).le) hz

omit [NeZero N] in
theorem mild.high_mean {a L H : ℕ} {κ : ℝ} {w : ZMod N → ℂ} (h : mild a κ w)
    (hκ : 0 ≤ κ) (ha : 0 < a) (hL : Nat.Coprime a L) (hh : 0 < H) (x : ZMod N) :
    ‖𝔼 j ∈ range a, highPart H w (x+↑(j*L:ℕ))‖ ≤ ((L:ℝ)+H/a)*κ := by
  let C := 𝔼 j ∈ range a, w (x+j)
  let T := ((L:ℝ)+H/a)*κ
  have h₁ : ‖(𝔼 j ∈ range a, w (x+↑(j*L:ℕ))) - C‖ ≤ T := by
    simpa only [Nat.cast_zero,add_zero] using h.arithmetic hκ ha hL (Nat.zero_le H) x
  have h₂ : ‖(𝔼 j ∈ range a, shortAv H w (x+↑(j*L:ℕ))) - C‖ ≤ T := by
    unfold shortAv
    rw [expect_comm]
    conv_lhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hh.ne') C]
    rw [← expect_sub_distrib]
    exact av_le (nonempty_range_iff.mpr hh.ne') (fun z hz =>
      h.arithmetic hκ ha hL (mem_range.mp hz).le x)
  unfold highPart
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul,expect_sub_distrib,norm_mul,norm_inv]
  norm_num
  have h₃ := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 j ∈ range a, w (x+↑(j*L:ℕ))) C (𝔼 j ∈ range a, shortAv H w (x+↑(j*L:ℕ)))
  rw [norm_sub_rev C] at h₃
  simp only [Nat.cast_mul] at h₁ h₂ h₃
  change _ ≤ T
  linarith

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]
variable {W : ℕ → ZMod N → ℂ} {κ : ℝ}

def tailChain : List (ℕ × ZMod N) → (ℕ → ZMod N → ℂ) → ℕ → ZMod N → ℂ
  | [], _, _, _ => 1
  | u::L, w, a, x => tailChain L w a x * star (chain L w (a+u.1) (x+u.2))

omit [NeZero N] in
theorem origin_split (L : List (ℕ × ZMod N)) (w : ℕ → ZMod N → ℂ) (a : ℕ) (x : ZMod N) :
    chain L w a x = w a x * tailChain L w a x := by
  induction L with
  | nil => simp [chain,tailChain]
  | cons u L ih => rw [chain,diff,ih,tailChain,mul_assoc]

omit [NeZero N] in
theorem tail_bound {A : ℕ} (h : boxSupport A W) (L : List (ℕ × ZMod N))
    (a : ℕ) (x : ZMod N) : ‖tailChain L W a x‖ ≤ 1 := by
  induction L with
  | nil => simp [tailChain]
  | cons u L ih =>
    exact bound_mul ih (by rw [norm_star]; exact (h.chain L).1 _ _)

omit [NeZero N] in
theorem chain_good {P : ℕ → Prop} {L : List (ℕ × ZMod N)} {a : ℕ}
    {x : ZMod N} (hw : ∀ a, ¬P a → ∀ x, W a x = 0)
    (h : chain L W a x ≠ 0) : Good L P a := by
  induction L generalizing a x with
  | nil =>
    change P a
    by_contra hn
    exact h (hw _ hn _)
  | cons u L ih =>
    rw [chain,diff] at h
    exact ⟨ih (left_ne_zero_of_mul h),ih (fun hz => by rw [hz,star_zero,mul_zero] at h; contradiction)⟩

omit [NeZero N] in
theorem chain_translate {A : ℕ} (h : boxSupport A W) (hκ : 0 ≤ κ) (hm : ∀ a, mild a κ (W a))
    (L : List (ℕ × ZMod N)) (a : ℕ) (x : ZMod N) (t : ℕ) (hd : denD L a ∣ t) :
    ‖chain L W a (x+t) - chain L W a x‖ ≤ 2^L.length * (t*κ) := by
  induction L generalizing a x with
  | nil =>
    simp only [chain,List.length_nil,pow_zero,one_mul]
    exact (hm a).multiple hκ hd x
  | cons u L ih =>
    have h₁ := ih a x (dvd_of_mul_right_dvd hd)
    have h₂ := ih (a+u.1) (x+u.2) (dvd_of_mul_left_dvd hd)
    rw [chain,diff,diff,add_right_comm x, List.length_cons,pow_succ',mul_assoc,two_mul]
    apply (product_error (by rw [norm_star]; exact (h.chain L).1 _ _) ((h.chain L).1 _ _)).trans
    rw [← star_sub,norm_star]
    exact add_le_add h₁ h₂

omit [NeZero N] in
theorem tail_translate {A : ℕ} (h : boxSupport A W) (hκ : 0 ≤ κ) (hm : ∀ a, mild a κ (W a))
    (L : List (ℕ × ZMod N)) (a : ℕ) (x : ZMod N) (t : ℕ) (hd : tailD L a ∣ t) :
    ‖tailChain L W a (x+t) - tailChain L W a x‖ ≤ 2^L.length * (t*κ) := by
  induction L with
  | nil =>
    simp only [tailChain,sub_self,norm_zero]
    positivity
  | cons u L ih =>
    have h₁ := ih (dvd_of_mul_right_dvd hd)
    have h₂ := chain_translate h hκ hm L (a+u.1) (x+u.2) t (dvd_of_mul_left_dvd hd)
    rw [tailChain,tailChain,add_right_comm x, List.length_cons,pow_succ',mul_assoc,two_mul]
    apply (product_error (by rw [norm_star]; exact (h.chain L).1 _ _) (tail_bound h L _ _)).trans
    rw [← star_sub,norm_star]
    exact add_le_add h₁ h₂

theorem crt_raw {A a H : ℕ} {w : ℕ → ZMod N → ℂ}
    (hκ : 0 ≤ κ) (hh : 0 < H) (hb : boxSupport A W)
    (hm : ∀ a, mild a κ (w a)) (hw : ∀ a, W a = highPart H (w a))
    (L : List (ℕ × ZMod N)) (ha : 0 < a) (hg : Nat.Coprime a (tailD L a)) :
    ‖𝔼 x, chain L W a x‖ ≤
      ((tailD L a:ℝ)+H/a)*κ + 2^L.length * (denD L a*κ) := by
  let R := tailD L a
  let f := chain L W a
  have hmi (a) : mild a κ (W a) := by rw [hw]; exact (hm a).high hh
  have h₁ (x : ZMod N) :
      ‖𝔼 j ∈ range a, f (x+↑(j*R:ℕ))‖ ≤
      ((R:ℝ)+H/a)*κ + 2^L.length * (denD L a*κ) := by
    let g := fun j : ℕ => W a (x+↑(j*R:ℕ)) * tailChain L W a x
    have hg₁ : ‖𝔼 j ∈ range a, g j‖ ≤ ((R:ℝ)+H/a)*κ := by
      unfold g
      rw [← expect_mul,norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (tail_bound hb L _ _))
      rw [hw a]
      exact (hm a).high_mean hκ ha hg hh x
    have hg₂ : ‖(𝔼 j ∈ range a, f (x+↑(j*R:ℕ))) -
        (𝔼 j ∈ range a, g j)‖ ≤ 2^L.length * (denD L a*κ) := by
      rw [← expect_sub_distrib]
      refine av_le (nonempty_range_iff.mpr ha.ne') ?_
      intro j hj
      unfold f g
      rw [origin_split,← mul_sub,norm_mul]
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (hb.1 _ _))
      refine le_trans (tail_translate hb hκ hmi L a x (j*R) (dvd_mul_left _ _)) ?_
      have ht : j*R ≤ denD L a := by
        rw [denD_eq]
        exact Nat.mul_le_mul_right _ (mem_range.mp hj).le
      gcongr
    rw [norm_sub_rev] at hg₂
    exact le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add hg₁ hg₂)
  have h₂ : (𝔼 x, 𝔼 j ∈ range a, f (x+↑(j*R:ℕ))) = 𝔼 x, f x := by
    rw [expect_comm]
    simp_rw [translate _ f]
    exact expect_const (nonempty_range_iff.mpr ha.ne') _
  change ‖𝔼 x, f x‖ ≤ _
  rw [← h₂]
  exact av_le univ_nonempty fun x _ => h₁ x

def crtLoss (l A H : ℕ) (κ : ℝ) : ℝ :=
  ((1+(2:ℝ)^l) * (2*A:ℝ)^(2^l) + H/A) * κ

theorem split_high {A H l : ℕ} {D : ℝ} {V w : ℕ → ZMod N → ℂ}
    (hV : Lines (ZMod N) l V)
    (hκ : 0 ≤ κ) (hh : 0 < H) (hb : boxSupport A w)
    (hm : ∀ a, mild a κ (w a)) (hp : ∀ a, ¬a.Prime → ∀ x, w a x = 0)
    (hd : 16 ≤ D) (hA : D^(4^l) ≤ A)
    (hc : crtLoss l A H κ < 1 / D^(4^l)) :
    size A (fun a x => V a x * highPart H (w a) x) < 1/D := by
  let P := fun a : ℕ => a.Prime ∧ A ≤ a ∧ a < 2*A
  let F := fun a => highPart H (w a)
  have hF (a : ℕ) (h : ¬P a) (x : ZMod N) : F a x = 0 := by
    have hz : ∀ x, w a x = 0 := by
      by_cases h₁ : a.Prime
      · exact hb.2 a (by unfold P at h; by_contra! h'; exact h ⟨h₁,h'.1,h'.2⟩)
      · exact hp a h₁
    simp [F,highPart,shortAv,hz]
  have hF' : boxSupport A F :=
    ⟨fun _ _ => high_bound (hb.1 _) _ _,fun a ha => hF a (by unfold P; omega)⟩
  have hD : 0 < D := by linarith
  have hA' : 0 < (A:ℝ) := lt_of_lt_of_le (by positivity) hA
  by_contra! h
  obtain ⟨L,hL,hS,hc'⟩ := eliminate hV false hd hA hF' h
  apply hc.not_ge
  refine hc'.trans (expect_le (nonempty_range_iff.mpr (by
    have : 0 < A := by exact_mod_cast hA'
    omega)) ?_)
  intro a _
  by_cases hz : ∀ x, chain L F a x = 0
  · rw [expect_eq_zero (fun x _ => hz x),norm_zero]
    unfold crtLoss
    positivity
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have hg := chain_good hF hx
  obtain ⟨hpr,ha₁,_⟩ := hg.origin
  have hcop := tail_coprime hpr ha₁ (fun u hu => (hS u hu).1)
    (hg.mono (fun _ h => h.2.2))
  refine (crt_raw hκ hh hF' hm (fun _ => rfl) L hpr.pos hcop).trans ?_
  have hbd := denD_bound L hg.top.2.2.le
  have htl : tailD L a ≤ denD L a := by rw [denD_eq]; exact Nat.le_mul_of_pos_left _ hpr.pos
  rw [hL] at hbd ⊢
  have hd₁ : (denD L a:ℝ) ≤ (2*A:ℝ)^(2^l) := by exact_mod_cast hbd
  have hd₂ : (tailD L a:ℝ) ≤ (2*A:ℝ)^(2^l) := by exact_mod_cast htl.trans hbd
  have h₃ : (H:ℝ)/a ≤ (H:ℝ)/A :=
    div_le_div_of_nonneg_left (by positivity) hA' (by exact_mod_cast ha₁)
  calc
    _ ≤ ((2*A:ℝ)^(2^l)+H/A)*κ + 2^l * ((2*A:ℝ)^(2^l)*κ) := by gcongr
    _ = _ := by unfold crtLoss; ring

theorem smooth_corr {N H : ℕ} [NeZero N] {g w : ZMod N → ℂ}
    (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, g x * shortAv H w x‖^2 ≤ 𝔼 x, ‖shortAv H g (x-↑H+1)‖^2 := by
  have he (x : ZMod N) :
      (𝔼 i ∈ range H, g (x-i)) = shortAv H g (x-↑H+1) := by
    refine expect_bij' (fun i _ => H-1-i) (fun i _ => H-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      have h := mem_range.mp hi
      have h₁ : H = (H-1-i)+i+1 := by omega
      have h₂ : (H:ZMod N) = ((H-1-i:ℕ):ZMod N)+i+1 := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:ZMod N)) h₁
      congr 1
      rw [h₂]
      abel
  have eq : (𝔼 x, g x * shortAv H w x) = 𝔼 x, w x * (𝔼 i ∈ range H, g (x-i)) := by
    simp only [shortAv,mul_expect]
    rw [expect_comm,expect_comm univ (range H)]
    refine expect_congr rfl (fun i _ => Fintype.expect_equiv (Equiv.addRight (i:ZMod N)) _ _ ?_)
    intro x
    simp only [Equiv.coe_addRight,add_sub_cancel_right,mul_comm]
  rw [eq]
  simp_rw [he]
  exact cs_weight univ _ _ (fun x _ => hw x)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem choose_length {R : ℝ} {N p : ℕ} (hr : 2 ≤ R) (hn : R^p ≤ N) :
    ∃ H : ℕ, 0 < H ∧ R^p*H ≤ N ∧ (N:ℝ) ≤ R^(p+1)*H := by
  have hp : 0 < R := by linarith
  let H := ⌊(N:ℝ)/R^p⌋₊
  have h₀ : 1 ≤ (N:ℝ)/R^p := (one_le_div (by positivity)).mpr hn
  have hh : 1 ≤ H := Nat.floor_pos.mpr h₀
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h₁ : (H:ℝ) ≤ (N:ℝ)/R^p := Nat.floor_le (by positivity)
  have h₂ : (N:ℝ)/R^p < H+1 := Nat.lt_floor_add_one _
  refine ⟨H,hh,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₁
  · rw [pow_succ,mul_assoc,mul_comm _ (R*H),← div_le_iff₀ (by positivity)]
    exact h₂.le.trans (by nlinarith)

theorem small_err {A B N k J : ℕ} {F : ℝ} (ha : (16:ℝ) ≤ A)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hN : (A:ℝ)^J ≤ N) (hJ : k + 4 ≤ J)
    (hB : 0 < B) (hF : F ≤ (A:ℝ)^k) :
    F/(A*B:ℝ) < 1/2 := by
  have h₁ : 0 < (A:ℝ) := by linarith
  have h₂ : (A:ℝ)^(k+4) ≤ N :=
    (pow_le_pow_right₀ (by linarith) hJ).trans hN
  rw [pow_add] at h₂
  have h₃ : (32:ℝ) < (A:ℝ)^4 := by
    have : (16:ℝ)^4 ≤ (A:ℝ)^4 := by gcongr
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_lt_mul_of_pos_left h₃ (by positivity : (0:ℝ) < (A:ℝ)^k)]

theorem small_enough {A B N J l : ℕ} {T : ℝ} (ha : (16:ℝ) ≤ A) (hB : 0 < B)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hN : (A:ℝ)^J ≤ N)
    (hJ : 2 * (2*(2^l)+4) * 6 + 5 ≤ J) (ht : T ≤ A) :
    (smallScale l A)^6 * (T / (A*B:ℝ)) < 1/2 := by
  have hA : 0 < (A:ℝ) := by linarith
  rw [← mul_div_assoc]
  have hle : 2*(A:ℝ) ≤ (A:ℝ)^2 := by nlinarith
  have h : (smallScale l A)^6 ≤ (A:ℝ)^(2 * (2*(2^l)+4) * 6) := by
    unfold smallScale
    rw [pow_mul (A:ℝ),pow_mul (A:ℝ)]
    gcongr
  refine small_err (k:=2 * (2*(2^l)+4) * 6 + 1) ha hab hN (by omega) hB ?_
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (smallScale l A)^6)).trans
    (mul_le_mul_of_nonneg_right h hA.le)

theorem atom_length {A B N H : ℕ} {R T : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hr : 16 ≤ R) (ht : T ≤ R)
    (hh : R^8 * H ≤ N) :
    32 * (R^4 * (T/(A*B:ℝ))) * H ≤ 1 := by
  have hR : 0 < R := by linarith
  have h₁ : 512*R^5 ≤ R^8 := by
    have hl : (16:ℝ)^3 ≤ R^3 := by gcongr
    linarith [mul_le_mul_of_nonneg_right (show 512 ≤ R^3 by linarith)
      (by positivity : 0 ≤ R^5)]
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R^4 * H)]

theorem crt_enough {A B N H l J : ℕ} {E : ℝ} (ha : E ≤ A) (he : 16 ≤ E)
    (hl : (2:ℝ)^l ≤ E) (hB : 0 < B) (hab : (N:ℝ) ≤ 16*(A*B:ℝ))
    (hN : (A:ℝ)^J ≤ N) (hJ : 2*(2^l)+8 ≤ J)
    (hh : E^4*H ≤ N) : crtLoss l A H (1/B) < 1/E := by
  have hA : (16:ℝ) ≤ A := he.trans ha
  have ha₀ : 0 < (A:ℝ) := by linarith
  have he₀ : 0 < E := by linarith
  have he₁ : 1 + (2:ℝ)^l ≤ (A:ℝ)^2 := by nlinarith
  have he₂ : (2*A:ℝ)^(2^l) ≤ (A:ℝ)^(2*(2^l)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have he₃ : E * ((1 + (2:ℝ)^l) * (2*A:ℝ)^(2^l)) * A ≤ (A:ℝ)^(2*(2^l)+4) := by
    rw [pow_add,show (A:ℝ)^(2*(2^l)) * A^4 =
      A * ((A:ℝ)^2 * (A:ℝ)^(2*(2^l))) * A by ring]
    gcongr
  have he₄ := small_err hA hab hN (by omega) hB he₃
  have he₅ : E*H/(A*B:ℝ) < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have ht : 64*E ≤ E^4 := by
      have h₆ : (16:ℝ)^3 ≤ E^3 := by gcongr
      linarith [mul_le_mul_of_nonneg_left (show 64 ≤ E^3 by linarith) he₀.le]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H),
      show (0:ℝ) < A*B by positivity]
  rw [lt_div_iff₀ he₀]
  have heq : crtLoss l A H (1/B) * E =
      E * ((1 + (2:ℝ)^l) * (2*A:ℝ)^(2^l)) * A/(A*B:ℝ) + E*H/(A*B:ℝ) := by
    unfold crtLoss
    field_simp
  rw [heq]
  linarith

end OGPLongProof.High

end
