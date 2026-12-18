import Conjectures.MolsTen.UuTargetKleinZero.Palette

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero.Close
open KTen KTen.Cl KTen.Front KTen.RunnerS

theorem s0_eq (a : Ax) (h : Mark) : s0 a.val h.val = (shade0 a h 0).val := by
  revert a h; decide
theorem s1_eq (a : Ax) (h : Mark) : s1 a.val h.val = (shade0 a h 1).val := by
  revert a h; decide

theorem tops0_mem (t : Packed) (h : Mark) (a : Ax) :
    bundle (topArm0 (readT t) h a) ∈ topsAt0 t h.val := by
  unfold topArm0
  rw [← arm_bundle,← top_code]
  fin_cases a
  · fin_cases h <;> exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))

theorem mids0_mem (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    bundle (midArm0 m h p) ∈ midsAt0 (encHs m) h.val := by
  obtain ⟨a, d⟩ := p
  unfold midArm0
  rw [← arm_bundle]
  have he : hAt (encHs m) h.val = encTri m h := by fin_cases h <;> rfl
  simp only [midsAt0, he, encTri, encPair, List.mem_cons, List.not_mem_nil, or_false]
  fin_cases a <;> fin_cases d <;> fin_cases h
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem line0_ok {t c : Packed} {m : MMap} {v : Lab → Triple} (hv : Complete v)
    (hc : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (v i))
    (h : Mark)
    (ha : bundle (v 1) ∈ topsAt0 t (h+2).val)
    (hb : bundle (v 2) ∈ midsAt0 (encHs m) (partner h).val)
    (hd : bundle (v 3) ∈ midsAt0 (encHs m) (partner h+2).val) :
    line0 t c (encHs m) h.val (bundle (v 0)) = true := by
  have ep : (partner h).val = Nat.mod h.val 2 := by fin_cases h <;> rfl
  have eq : (partner h+2).val = Nat.mod h.val 2 + 2 := by fin_cases h <;> rfl
  rw [ep] at hb
  rw [eq] at hd
  apply List.any_eq_true.mpr
  refine ⟨_, ha, both ⟨clear_of _ _ (separated hv (i:=0) (j:=1) (by decide)), ?_⟩⟩
  refine List.any_eq_true.mpr ⟨_, hb, both ⟨?_, ?_⟩⟩
  · apply clear_of
    intro k hk hj
    rcases (lor_bit _ _ _).mp hk with hk|hk <;> exact separated hv (by decide) k hk hj
  refine List.any_eq_true.mpr ⟨_, hd, both ⟨?_, ?_⟩⟩
  · apply clear_of
    intro k hk hj
    simp only [lor_bit] at hk
    rcases hk with (hk|hk)|hk <;> exact separated hv (by decide) k hk hj
  exact fill_ok hv (ready_block hv hc) _ (by decide +kernel)

theorem down0_ok {t c : Packed} {m : MMap} (hl : Low0 (readT t) (readC c) m) :
    down0 t c (encHs m) = true := by
  obtain ⟨b,hl⟩ := hl
  have hit (h : Mark) (z : Fin 3) :
      line0 t c (encHs m) h.val (seed (pin b h z 0).val (pin b h z 1).val (pin b h z 2).val) = true := by
    obtain ⟨a,p,q,r,hc,he⟩ := hl h z
    let v := pin b h z
    let g := layout (fun i => small (v i)) (topArm0 (readT t) (h+2) a)
      (midArm0 m (partner h) p) (midArm0 m (partner h+2) q) r
    have hg : Complete g := layout_ok he
    have hg' : ∀ i : Lab, 4 ≤ i.val → Core (readT t) (readC c) m (g i) := layout_core hc
    have hp := line0_ok hg hg' h (tops0_mem t (h+2) a) (mids0_mem m (partner h) p)
      (mids0_mem m (partner h+2) q)
    change line0 t c (encHs m) h.val (bundle (fun i => small (v i))) = true at hp
    rw [seed_eq] at hp
    exact hp
  refine both ⟨hit 0 2,both ⟨hit 1 2,both ⟨hit 2 2,both ⟨hit 3 2,?_⟩⟩⟩⟩
  cases b
  · exact Bool.or_eq_true_iff.mpr (.inl (both ⟨hit 0 0,both ⟨hit 1 0,both ⟨hit 2 0,
      both ⟨hit 3 0,hit 0 1⟩⟩⟩⟩))
  · exact Bool.or_eq_true_iff.mpr (.inr (both ⟨hit 0 0,both ⟨hit 1 0,both ⟨hit 2 0,
      both ⟨hit 3 0,hit 0 1⟩⟩⟩⟩))

theorem not_top0 {f t c : Packed} {m : MMap} (hm : Middle0 (decode f) (readT t) (readC c) m)
    (a : Ax) (h : Mark) (d : Fin 2) :
    (tmask (coord t a)).testBit (3*code (m a h d)) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨j, hj⟩ := (tmask_hit _ _ _).mp he
  exact hm.disj a h d j hj.symm

theorem chart0_pick {f t c : Packed} {m : MMap}
    (hm : Middle0 (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (q : Mark) (h₀ : MarkHit f m a h 0 (v.val+36*q.val))
    (h₁ : MarkHit f m a h 1 (v.val+36*(q+2).val)) :
    encPair m a h ∈ chart0 f t c a h.val v.val := by
  apply List.mem_filterMap.mpr
  refine ⟨q.val, List.mem_range.mpr q.isLt, ?_⟩
  have hx := box_hit h₀
  have hy := box_hit h₁
  have h0 : colorAt (coord c a) (code (m a h 0)) = s0 a.val h.val := by
    rw [s0_eq]; exact hm.tint a h 0
  have h1 : colorAt (coord c a) (code (m a h 1)) = s1 a.val h.val := by
    rw [s1_eq]; exact hm.tint a h 1
  have hl := not_top0 hm a h 0
  have hr := not_top0 hm a h 1
  have pq : Nat.mod (q.val+2) 4 = (q+2).val := rfl
  simp only [pq, hx, hy, h0, h1, hl, hr, Bool.not_false, Bool.and_true,
    Nat.beq_refl, Bool.cond_true, encPair]

theorem chart0_meet {f t c : Packed} {m : MMap}
    (hm : Middle0 (decode f) (readT t) (readC c) m) (a : Ax) (h : Mark) (v : Fin 36)
    (hv : Meet f m a h v.val) :
    encPair m a h ∈ chart0 f t c a h.val v.val := by
  obtain ⟨k, hk, hq⟩ := hv
  let q : Mark := ⟨k, by omega⟩
  have hh : (q+2).val = k+2 := by change (k+2) % 4 = k+2; omega
  rcases hq with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · apply chart0_pick hm a h v q
    · exact h₀
    · rw [hh, show v.val+36*(k+2)=v.val+36*k+72 by omega]; exact h₁
  · have hh' : (q+2+2).val = k := by change ((k+2) % 4+2) % 4 = k; omega
    apply chart0_pick hm a h v (q+2)
    · rw [hh, show v.val+36*(k+2)=v.val+36*k+72 by omega]; exact h₀
    · rwa [hh']

def Routes (f : Packed) (m : MMap) (rel : Packed) : Prop :=
  ∀ h : Mark, ∃ x y z : Nat, x < 6 ∧ y < 6 ∧ z < 6 ∧
    Meet f m 0 h (6*x+y) ∧ Meet f m 1 h (6*y+z) ∧ Meet f m 2 h (6*x+z) ∧
    rel.1.testBit (36*h.val+(6*x+y)) = true ∧ rel.2.1.testBit (36*h.val+(6*y+z)) = true ∧
    rel.2.2.testBit (36*h.val+(6*x+z)) = true

theorem routes {f t : Packed} {c : ColMap} {m : MMap} {rel : Packed}
    (hf : Legal (decode f)) (hm : Middle0 (decode f) (readT t) c m) (hr : Supports f m rel) :
    Routes f m rel := by
  intro h
  obtain ⟨x,y,z,hx,hy,hz,h0,h1,h2⟩ := split0_sound f (readT t) c m hf hm h
  exact ⟨x,y,z,hx,hy,hz,h0,h1,h2,hr 0 h _ (by omega) h0,hr 1 h _ (by omega) h1,hr 2 h _ (by omega) h2⟩

theorem links_of {f rel : Packed} {m : MMap} (hr : Routes f m rel) :
    KTen.Support.Links rel.1 rel.2.1 rel.2.2 := by
  intro h hh
  obtain ⟨x,y,z,hx,hy,hz,_,_,_,h0,h1,h2⟩ := hr ⟨h,hh⟩
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  simp only [Nat.add_assoc]
  exact ⟨h0,h1,h2⟩

theorem menu0_mem {f t c rel : Packed} {m : MMap}
    (hm : Middle0 (decode f) (readT t) (readC c) m) (hr : Routes f m rel) (h : Mark) :
    encTri m h ∈ menu0 f t c rel h.val := by
  obtain ⟨x,y,z,hx,hy,hz,H0,H1,H2,w0,w1,w2⟩ := hr h
  have h0 : 6*x+y < 36 := by omega
  have h1 : 6*y+z < 36 := by omega
  have h2 : 6*x+z < 36 := by omega
  have g0 := row_keep h0 w0
  have g1 := row_keep h1 w1
  have g2 := row_keep h2 w2
  have g0' := scan_keep (w:=36) (Nat.lt_succ_of_le Nat.and_le_right : rowBits rel.1 h.val < 2^36)
    (by decide) g0
  have g1' := scan_keep (w:=6)
    (Nat.lt_succ_of_le Nat.and_le_right : sext (rowBits rel.2.1 h.val) y < 2^6)
    (by decide) (sext_keep hz g1)
  apply List.mem_flatMap.mpr
  refine ⟨6*x+y, g0', ?_⟩
  have E0 : Nat.div (6*x+y) 6 = x := by change (6*x+y)/6=x; omega
  have E1 : Nat.mod (6*x+y) 6 = y := by change (6*x+y) % 6=y; omega
  simp only [KTen.Batch.forceN_eq,E0, E1]
  refine List.mem_flatMap.mpr ⟨z, List.mem_filter.mpr ⟨g1', g2⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 0 h, chart0_meet hm 0 h ⟨_, h0⟩ H0, ?_⟩
  refine List.mem_flatMap.mpr ⟨encPair m 1 h, chart0_meet hm 1 h ⟨_, h1⟩ H1, ?_⟩
  exact List.mem_map.mpr ⟨encPair m 2 h, chart0_meet hm 2 h ⟨_, h2⟩ H2, rfl⟩

variable {f t c : Packed} {m : MMap}

theorem tri_apart0 (hm : Middle0 (decode f) (readT t) (readC c) m) {h k : Mark}
    (hne : h ≠ k) (i : Nat)
    (hh : (triMask (encTri m h)).testBit i = true)
    (hk : (triMask (encTri m k)).testBit i = true) : False := by
  obtain ⟨a,d,ha⟩ := tri_hit _ _ _ hh
  obtain ⟨b,j,hb⟩ := tri_hit _ _ _ hk
  have hl := code_lt (m a h d)
  have hr := code_lt (m b k j)
  have e : a = b := Fin.ext (by omega)
  subst b
  have he : m a h d = m a k j := code_inj (by omega)
  have hh' := hm.inject a (show (fun hd : Mark × Fin 2 => m a hd.1 hd.2) (h,d) =
    (fun hd : Mark × Fin 2 => m a hd.1 hd.2) (k,j) from he)
  exact hne (congrArg Prod.fst hh')

theorem walk0_ok {rel : Packed} (hr : Routes f m rel) (hm : Middle0 (decode f) (readT t) (readC c) m) {g : Hs → Bool}
    (hg : g (encHs m) = true) : walk0 f t c rel g = true := by
  apply List.any_eq_true.mpr
  refine ⟨encTri m 0, menu0_mem hm hr 0, List.any_eq_true.mpr ⟨encTri m 1,menu0_mem hm hr 1,?_⟩⟩
  apply both
  refine ⟨clear_of _ _ (tri_apart0 hm (h:=0) (k:=1) (by decide)),?_⟩
  refine List.any_eq_true.mpr ⟨encTri m 2,menu0_mem hm hr 2,both ⟨?_,?_⟩⟩
  · apply clear_of
    intro i hi hj
    rcases (lor_bit _ _ _).mp hi with hi|hi <;> exact tri_apart0 hm (by decide) i hi hj
  refine List.any_eq_true.mpr ⟨encTri m 3,menu0_mem hm hr 3,both ⟨?_,hg⟩⟩
  apply clear_of
  intro i hi hj
  rcases (lor_bit _ _ _).mp hi with hi|hi
  · rcases (lor_bit _ _ _).mp hi with hi|hi <;> exact tri_apart0 hm (by decide) i hi hj
  · exact tri_apart0 hm (by decide) i hi hj

theorem close_false {rel : Packed} (hm : Middle0 (decode f) (readT t) (readC c) m)
    (hl : Low0 (readT t) (readC c) m) (hr : Routes f m rel) :
    close0 f t c rel = false := by
  rw [close0,walk0_ok hr hm (down0_ok hl)]
  rfl


open KZero.Palette KZero.Eval
variable {g : Packed} {col : ColMap} {i : Nat}

theorem unblocked (hw : Cert t g col 0 i)
    (hm : Middle0 (decode f) (readT t) col m) (h : Mark) (d : Fin 2) :
    (ban g t.1 i).testBit (canonical g.2.1 g.2.2 (code (m 0 h d))) = false := by
  apply Bool.eq_false_iff.mpr
  change (Palette.block g t.1 >>> (144*i)).testBit
    (canonical g.2.1 g.2.2 (index (m 0 h d))) ≠ true
  rw [ne_eq,Nat.testBit_shiftRight,canon_index,hw.free rfl _,hm.tint]
  fin_cases d <;> simp [shade0]

theorem diag_tail (g : Packed) (w b d h v q : Nat) {acc : List Nat} {x : Nat}
    (hx : x ∈ acc) : x ∈ diag g w b d h v q acc := by
  unfold diag
  dsimp only
  cases (w.testBit _) <;> simp [hx]

theorem diag_pick (hw : Cert t g col 0 i)
    (hm : Middle0 (decode f) (readT t) col m)
    (h : Mark) (v : Fin 36) (k : Nat) (hk : k < 2)
    (a b : Fin 2) (hne : a ≠ b)
    (ha : MarkHit f m 0 h a (v.val+36*k))
    (hb : MarkHit f m 0 h b (v.val+36*k+72)) (acc : List Nat) :
    pairMask (encPair m 0 h) ∈ diag g (ban g t.1 i) f.2.1 f.2.2 h.val v.val k acc := by
  have hb0 (q : Mark) (d : Fin 2) (hs : MarkHit f m 0 h d (v.val+36*q.val)) :
      box f.2.1 f.2.2 h.val (quadCell 0 v.val q.val) = code (m 0 h d) := by
    have H := box_hit hs
    rw [show coord f ((0 : Ax)+1) = f.2.1 from rfl,
        show coord f ((0 : Ax)+2) = f.2.2 from rfl,show dir 0 = 0 from rfl] at H
    exact H
  have ha' := hb0 ⟨k,by omega⟩ a ha
  rw [show v.val+36*k+72=v.val+36*(k+2) by omega] at hb
  have hb' := hb0 ⟨k+2,by omega⟩ b hb
  dsimp only at ha' hb'
  unfold diag
  dsimp only
  rw [ha',hb',unblocked hw hm,Bool.cond_false]
  refine List.mem_cons.mpr (Or.inl ?_)
  have hn : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) :=
    (show ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) from by decide) a b hne
  rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Nat.or_comm _ _

theorem shadow_mem (hw : Cert t g col 0 i)
    (hm : Middle0 (decode f) (readT t) col m)
    (x : Nat) (h : Mark) (v : Fin 36) (hit : Meet f m 0 h v.val)
    (hx : x.testBit (36*h.val+v.val) = true) :
    pairMask (encPair m 0 h) ∈ shadow f.2.1 f.2.2 g (ban g t.1 i) h.val x := by
  have H := scan_keep (w:=36) (Nat.lt_succ_of_le Nat.and_le_right : rowBits x h.val < 2^36)
    (by decide) (row_keep v.isLt hx)
  refine List.mem_flatMap.mpr ⟨v.val,H,?_⟩
  rw [KTen.Batch.forceN_eq]
  obtain ⟨k,hk,hq⟩ := hit
  have he (acc : List Nat) : pairMask (encPair m 0 h) ∈
      diag g (ban g t.1 i) f.2.1 f.2.2 h.val v.val k acc := by
    rcases hq with ⟨a,b⟩ | ⟨a,b⟩
    · exact diag_pick hw hm h v k hk 0 1 (by decide) a b acc
    · exact diag_pick hw hm h v k hk 1 0 (by decide) a b acc
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact he _
  · exact diag_tail _ _ _ _ _ _ _ (he [])

theorem pair_apart (hm : Middle0 (decode f) (readT t) col m) {h k : Mark}
    (hne : h ≠ k) (j : Nat)
    (hh : (pairMask (encPair m 0 h)).testBit j = true)
    (hk : (pairMask (encPair m 0 k)).testBit j = true) : False := by
  obtain ⟨a,ha⟩ := (pair_hit _ _ _ _).mp hh
  obtain ⟨b,hb⟩ := (pair_hit _ _ _ _).mp hk
  have he : m 0 h a = m 0 k b := code_inj (by omega)
  have eq : (h,a) = (k,b) := hm.inject 0 he
  exact hne (congrArg Prod.fst eq)

theorem feasible_ok {rel : Packed} (hw : Cert t g col 0 i)
    (hm : Middle0 (decode f) (readT t) col m) (hr : Routes f m rel) :
    feasible f.2.1 f.2.2 g (ban g t.1 i) rel.1 = true := by
  have mem (h : Mark) : pairMask (encPair m 0 h) ∈
      shadow f.2.1 f.2.2 g (ban g t.1 i) h.val rel.1 := by
    obtain ⟨x,y,z,hx,hy,_,h0,_,_,w0,_,_⟩ := hr h
    exact shadow_mem hw hm rel.1 h ⟨6*x+y,by omega⟩ h0 w0
  refine List.any_eq_true.mpr ⟨_,mem 0,List.any_eq_true.mpr ⟨_,mem 1,both ⟨?_,?_⟩⟩⟩
  · exact clear_of _ _ (pair_apart hm (h:=0) (k:=1) (by decide))
  refine List.any_eq_true.mpr ⟨_,mem 2,both ⟨?_,?_⟩⟩
  · apply clear_of
    intro j hj hk
    rcases (lor_bit _ _ _).mp hj with hj|hj <;> exact pair_apart hm (by decide) j hj hk
  refine List.any_eq_true.mpr ⟨_,mem 3,?_⟩
  apply clear_of
  intro j hj hk
  simp only [lor_bit] at hj
  rcases hj with (hj|hj)|hj <;> exact pair_apart hm (by decide) j hj hk

open KTen.Support
private theorem compose_hit (x y h i j k : Nat)
    (hh : h < 4) (hi : i < 6) (hj : j < 6) (hk : k < 6)
    (hx : x.testBit (36*h+6*i+j) = true)
    (hy : y.testBit (36*h+6*j+k) = true) :
    (compose x y).testBit (36*h+6*i+k) = true := by
  have a : x.testBit (h*36+(i*6+j)) = true := by
    simpa only [Nat.mul_comm h 36,Nat.mul_comm i 6,Nat.add_assoc] using hx
  have b : y.testBit (h*36+(j*6+k)) = true := by
    simpa only [Nat.mul_comm h 36,Nat.mul_comm j 6,Nat.add_assoc] using hy
  have q := Gate.times_mem 1 1 h x y i j k (by simpa using hh) hi hj hk a b
  simpa only [compose,Nat.mul_comm h 36,Nat.mul_comm i 6,Nat.add_assoc] using q

theorem narrow {x y z : Nat} (hr : Routes f m (x,y,z)) :
    Routes f m (Nat.land x (compose z (KTen.Support.flip y)), y, z) := by
  intro h
  obtain ⟨p,q,r,hp,hq,hr',a,b,c,hx,hy,hz⟩ := hr h
  refine ⟨p,q,r,hp,hq,hr',a,b,c,?_,hy,hz⟩
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true_iff]
  refine ⟨hx,?_⟩
  rw [← Nat.add_assoc] at hy hz ⊢
  exact compose_hit z (KTen.Support.flip y) h.val p r q h.isLt hp hr' hq hz
    (flip_hit y h.val q r h.isLt hq hr' hy)

theorem via_false {x y z q r : Nat} (hw : Cert t g col 0 i)
    (hm : Middle0 (decode f) (readT t) col m) (hl : Low0 (readT t) col m)
    (hq : edgeAt q = col 1) (hr : edgeAt r = col 2) (hu : Routes f m (x,y,z)) :
    Eval.via f t g i q r x y z = false := by
  let u := Nat.land x (compose z (KTen.Support.flip y))
  have H : Routes f m (u,y,z) := narrow hu
  have F : feasible f.2.1 f.2.2 g (ban g t.1 i) u = true := feasible_ok hw hm H
  have eh (p : Nat) (hp : edgeAt p = col 0) : readC (p,q,r) = col := by
    funext a; fin_cases a
    · exact hp
    · exact hq
    · exact hr
  have E := hw.read
  rw [ink,ite_eq_left rfl,show coord t 0 = t.1 from rfl] at E
  have e := eh _ E
  unfold Eval.via
  rw [KTen.Batch.forceN_eq]
  change (bif feasible f.2.1 f.2.2 g (ban g t.1 i) u then
    attempt f t (Eval.colors g t.1 i false) q r u y z else true) = false
  rw [F,Bool.cond_true,attempt]
  simp only [KTen.Batch.forceN_eq]
  exact close_false (by rwa [e]) (by rwa [e]) H

end KZero.Close
