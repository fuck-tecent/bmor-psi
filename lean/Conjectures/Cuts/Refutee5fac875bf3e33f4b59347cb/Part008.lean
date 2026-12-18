import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part007

section
open Finset
open scoped Classical BigOperators

variable {Ω I : Type} {K n u i j : ℕ}

def sqMLayerMask (l : Ω → ℕ) {K : ℕ} (a : Fin (K+1) × Fin (K+1)) (x : Ω) : Prop :=
  a.1.val ≤ l x ∧ l x ≤ a.2.val

def sqMIndex (T : Finset I) (l : I → ℕ) (i j : ℕ) :=
  T.filter (fun x => i ≤ l x ∧ l x ≤ j)

def sqMCumul (T : Finset I) (l : I → ℕ) (i : ℕ) := (T.filter fun x => l x ≤ i).card

lemma sqMIndexSub (T : Finset I) (l : I → ℕ) (i j : ℕ) :
    sqMIndex T l i j ⊆ T := filter_subset _ _

lemma sqMIndexPrefix (T : Finset I) (l : I → ℕ) (i : ℕ) :
    (sqMIndex T l 0 i).card = sqMCumul T l i := by
  simp [sqMIndex,sqMCumul]

lemma sqMCumulMono (T : Finset I) (l : I → ℕ) : Monotone (sqMCumul T l) := by
  intro i j hij
  unfold sqMCumul
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hij⟩

lemma sqMCumulEnd {T : Finset I} {l : I → ℕ} (h : ∀ i ∈ T, l i ≤ K) :
    sqMCumul T l K = T.card := by
  rw [sqMCumul,filter_true_of_mem h]

lemma sqMIndexSplit {T : Finset I} {l : I → ℕ} (h : i ≤ j) :
    sqMCumul T l i + (sqMIndex T l (i+1) j).card = sqMCumul T l j := by
  have hh := card_filter_add_card_filter_not (s:=T.filter (fun k => l k ≤ j)) (fun k => l k ≤ i)
  have he : (T.filter (fun k => l k ≤ j)).filter (fun k => l k ≤ i) = T.filter (fun k => l k ≤ i) := by
    ext x; simp only [mem_filter]; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun a => ⟨⟨a.1,a.2.trans h⟩,a.2⟩⟩
  have he' : (T.filter (fun k => l k ≤ j)).filter (fun k => ¬ l k ≤ i) =
      sqMIndex T l (i+1) j := by
    ext x; simp only [sqMIndex,mem_filter,not_le, Nat.lt_iff_add_one_le]; tauto
  rwa [he,he'] at hh

lemma sqMIndexSingle (T : Finset I) (l : I → ℕ) (i : ℕ) :
    (if i=0 then 0 else sqMCumul T l (i-1)) + (sqMIndex T l i i).card =
      sqMCumul T l i := by
  cases i with
  | zero => simp [sqMIndexPrefix]
  | succ i =>
    simpa using sqMIndexSplit (T:=T) (l:=l) (Nat.le_succ i)

lemma sqMIndexPass {T : Finset I} {l : Ω → ℕ} {x : I → Ω}
    (hi : i ≤ K) (hj : j ≤ K) (a : I) (ha : a ∈ sqMIndex T (l ∘ x) i j) :
    sqMLayerMask l (K:=K) (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩) (x a) := (mem_filter.mp ha).2

lemma sqMIndexBudget {S : Finset I} (ht : n+n ≤ u) (hs : u ≤ S.card)
    {B δ : ℝ} (hd : 0 < δ) (hB : 0 ≤ B)
    {k : ℕ} (hk : k ≤ 1101) (hm : 1101*B ≤ (n:ℝ)*δ) :
    (k:ℝ) * B ≤ ((S.card:ℝ)-n)*δ := by
  have h1 : (k:ℝ) ≤ 1101 := by exact_mod_cast hk
  have h2 : (n:ℝ) + n ≤ S.card := by exact_mod_cast ht.trans hs
  exact (mul_le_mul_of_nonneg_right h1 hB).trans
    (hm.trans (mul_le_mul_of_nonneg_right (by linarith only [h2]) hd.le))
end





section
open Finset
open scoped Pointwise

def sqMInt (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)) m

lemma sqMIntSpec {x : ℤ} {m : ℕ} : x ∈ sqMInt m ↔ |x| ≤ (m : ℤ) := by
  simp [sqMInt, abs_le]

lemma sqMIntCard (m : ℕ) : (sqMInt m).card = 2 * m + 1 := by
  unfold sqMInt
  rw [Int.card_Icc]
  omega

lemma sqMIntParts {x : ℤ} {m c : ℕ} (h : |x| ≤ (c : ℤ) * m) :
    ∃ z ∈ sqMInt c, |x - z * m| ≤ (m : ℤ) := by
  have hx := abs_le.mp h
  by_cases hm : m = 0
  · exact ⟨0, sqMIntSpec.mpr (by simp), by subst m; simp_all⟩
  have hm' : (0 : ℤ) < m := by omega
  refine ⟨x / m, sqMIntSpec.mpr (abs_le.mpr ⟨?_, ?_⟩), ?_⟩
  · apply (Int.le_ediv_iff_mul_le hm').2
    simpa [neg_mul] using hx.1
  · by_contra! hlt
    have hbad := (Int.le_ediv_iff_mul_le hm').1 (Int.add_one_le_of_lt hlt)
    rw [add_mul, one_mul] at hbad
    omega
  · rw [mul_comm, ← Int.emod_def]
    have := Int.emod_nonneg x hm'.ne'
    rw [abs_le]
    have := Int.emod_lt_of_pos x hm'
    omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMVec (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ => sqMInt m)

lemma sqMVecSpec {c : ι → ℤ} {m : ℕ} : c ∈ sqMVec ι m ↔ ∀ i, |c i| ≤ (m : ℤ) := by
  simp [sqMVec, Fintype.mem_piFinset, sqMIntSpec]

lemma sqMVecCard (m : ℕ) :
    (sqMVec ι m).card = (2 * m + 1) ^ Fintype.card ι := by
  simp [sqMVec, Fintype.card_piFinset, sqMIntCard]

def sqMForm (a : ι → G) : (ι → ℤ) →+ G where
  toFun x := ∑ i, x i • a i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, sum_add_distrib]

def sqMPacket (a : ι → G) (s : G) (N W : ℕ) : Finset G :=
  ((sqMVec ι N) ×ˢ (sqMInt W)).image (fun p => sqMForm a p.1 + p.2 • s)

lemma sqMPacketSpec {a : ι → G} {s x : G} {N W : ℕ} :
    x ∈ sqMPacket a s N W ↔ ∃ p : ι → ℤ, (∀ i, |p i| ≤ (N : ℤ)) ∧
        ∃ e : ℤ, |e| ≤ (W : ℤ) ∧ x = sqMForm a p + e • s := by
  simp [sqMPacket, sqMIntSpec, sqMVecSpec, eq_comm, and_assoc]

lemma sqMPacketZero (a : ι → G) (s : G) (N W : ℕ) :
    0 ∈ sqMPacket a s N W :=
  sqMPacketSpec.mpr ⟨0, by simp, 0, by simp, by simp⟩

lemma sqMPacketDiff {a : ι → G} {s x y : G} {N W : ℕ}
    (hx : x ∈ sqMPacket a s N W) (hy : y ∈ sqMPacket a s N W) :
    x - y ∈ sqMPacket a s (2*N) (2*W) := by
  obtain ⟨p,hp,e,he,rfl⟩ := sqMPacketSpec.mp hx
  obtain ⟨q,hq,f,hf,rfl⟩ := sqMPacketSpec.mp hy
  refine sqMPacketSpec.mpr ⟨p-q, fun i => ?_, e-f, ?_, ?_⟩
  · rw [Pi.sub_apply]
    have := abs_le.mp (hp i)
    have := abs_le.mp (hq i)
    rw [abs_le]
    omega
  · rw [abs_le] at he hf ⊢
    omega
  · rw [map_sub, sub_smul]
    abel

lemma sqMPacketTotal (a : ι → G) (s : G) (N W : ℕ) :
    (sqMPacket a s N W).card ≤ (2*N+1)^(Fintype.card ι) * (2*W+1) := by
  unfold sqMPacket
  refine card_image_le.trans ?_
  rw [card_product, sqMVecCard, sqMIntCard]

lemma sqMPacketDilate (a : ι → G) (s : G) (N W c : ℕ) :
    (sqMPacket a s (c*N) (c*W)).card ≤
      ((2*c+1)^(Fintype.card ι) * (2*c+1)) * (sqMPacket a s N W).card := by
  have inc : sqMPacket a s (c*N) (c*W) ⊆
      sqMPacket (fun i => (N:ℤ) • a i) ((W:ℤ) • s) c c + sqMPacket a s N W := by
    intro x hx
    obtain ⟨p,hp,e,he,rfl⟩ := sqMPacketSpec.mp hx
    push_cast at hp he
    choose z hz hu using fun i => sqMIntParts (hp i)
    obtain ⟨m, hm, hv⟩ := sqMIntParts he
    refine mem_add.mpr ⟨_,sqMPacketSpec.mpr ⟨z,fun i => sqMIntSpec.mp (hz i),
      m, sqMIntSpec.mp hm,rfl⟩,_,sqMPacketSpec.mpr ⟨fun i => p i-z i*N,hu,
      e-m*W,hv,rfl⟩,?_⟩
    change (∑ i, z i • ((N:ℤ) • a i)) + m • ((W:ℤ) • s) +
        ((∑ i, (p i-z i*N) • a i) + (e-m*W) • s) = (∑ i, p i • a i) + e • s
    simp only [sub_smul, mul_smul, sum_sub_distrib]
    abel
  exact (card_le_card inc).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ (sqMPacketTotal _ _ _ _)))

def sqMArm (a : G) (N : ℕ) : Finset G := (sqMInt N).image (fun n => n • a)

lemma sqMArmMul {m N : ℕ} (a : G) (h : m ≤ N) : m • a ∈ sqMArm a N :=
  mem_image.mpr ⟨m, sqMIntSpec.mpr (by rw [abs_le]; omega), by simp⟩



lemma sqMArmOverlap {a d : G} {P : Finset G} {R N : ℕ}
    (hp : 0 < P.card) (hslow : (P + sqMArm a N).card ≤ R * P.card)
    (hstep : ∀ j : ℕ, j ≤ R → j • d ∈ sqMArm a N) :
    ∃ n : ℕ, 0 < n ∧ n ≤ R ∧ ∃ x ∈ P, ∃ y ∈ P, n • d = x - y := by
  have hcard : (P + sqMArm a N).card < ((range (R+1)) ×ˢ P).card := by
    rw [card_product, card_range, add_mul, one_mul]
    omega
  obtain ⟨⟨j,x⟩,hj,⟨k,y⟩,hk,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun p : ℕ × G => p.2 + p.1 • d) hcard (by
      intro p h
      simp only [mem_coe, mem_product, mem_range] at h
      exact mem_add.mpr ⟨_,h.2,_,hstep _ (by omega),rfl⟩)
  simp only [mem_product,mem_range] at hj hk
  change x + j • d = y + k • d at he
  rcases lt_trichotomy j k with h | h | h
  · refine ⟨k-j,by omega,by omega,x,hj.2,y,hk.2,?_⟩
    rw [← Nat.sub_add_cancel h.le, add_smul] at he
    apply eq_sub_iff_add_eq.mpr
    refine add_right_cancel (b := j • d) ?_
    exact (by rw [he]; abel)
  · subst k
    exact False.elim (hne (Prod.ext rfl (add_right_cancel he)))
  · refine ⟨j-k,by omega,by omega,y,hk.2,x,hj.2,?_⟩
    rw [← Nat.sub_add_cancel h.le, add_smul] at he
    apply eq_sub_iff_add_eq.mpr
    refine add_right_cancel (b := k • d) ?_
    exact (by rw [← he]; abel)

end




section
open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMSeparated (s : G) (W : ℕ) (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ k : ℤ, |k| ≤ 2*(W:ℤ) → x-y = k • s → x=y

def sqMRootBound (R : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ R → ∀ x : G, ∀ B : Finset G, (∀ y ∈ B, n • y = x) → B.card ≤ n

lemma sqMGridInj {s : G} {W w : ℕ} {A : Finset G}
    (hs : sqMSeparated s W A) (hw : w ≤ W)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j) :
    Set.InjOn (fun p : G × ℕ => p.1 + p.2 • s) ↑(A ×ˢ range (w+1)) := by
  rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj h
  simp only [mem_coe, mem_product, mem_range] at hxi hyj
  change x + i • s = y + j • s at h
  have he : x=y := hs x hxi.1 y hyj.1 ((j:ℤ)-i) (by rw [abs_le]; omega) (by
    simp only [sub_smul, Nat.cast_smul_eq_nsmul]
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using h)
  subst y
  exact Prod.ext rfl (ht i j (by omega) (by omega) (add_left_cancel h))

lemma sqMGridPrice {R W : ℕ} {s : G} {A Q : Finset G}
    (hr : 0 < R) (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hQ : ∀ x ∈ A, ∃ n : ℕ, 0 < n ∧ n ≤ R ∧
      ∀ i : ℕ, i ≤ W/R → n • (x+i • s) ∈ Q) :
    A.card * (W+1) ≤ R^3 * Q.card := by
  classical
  choose! n hn using hQ
  let S := A ×ˢ range (W/R+1)
  let u (p : G × ℕ) := p.1 + p.2 • s
  let f (p : G × ℕ) := (n p.1, n p.1 • u p)
  have hc : S.card ≤ R * ((Icc 1 R) ×ˢ Q).card := by
    refine card_le_mul_card_image_of_maps_to (f:=f) ?_ R ?_
    · rintro ⟨x,i⟩ hp
      simp only [S,mem_product,mem_range] at hp
      have hh := hn x hp.1
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hh.1,hh.2.1⟩,hh.2.2 i (by omega)⟩
    · rintro ⟨j,y⟩ h
      obtain ⟨hj,hy⟩ := mem_product.mp h
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      let F := S.filter (fun p => f p=(j,y))
      have hi : Set.InjOn u ↑F :=
        (sqMGridInj hs (Nat.div_le_self W R) ht).mono (by
          intro p hp; exact (mem_filter.mp hp).1)
      change F.card ≤ R
      rw [← card_image_of_injOn hi]
      refine le_trans (hroot j hj1 hj2 y _ ?_) hj2
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      have he := (mem_filter.mp hp).2
      change (n p.1, n p.1 • u p) = (j,y) at he
      simp only [Prod.mk.injEq] at he
      simpa only [he.1] using he.2
  simp only [S,card_product,card_range,Nat.card_Icc] at hc
  rw [show R+1-1=R by omega] at hc
  have hw : W+1 ≤ (W/R+1)*R := by
    have := Nat.mod_add_div W R
    have := Nat.mod_lt W hr
    rw [add_mul,one_mul,mul_comm (W/R)]
    omega
  calc
    _ ≤ A.card * ((W/R+1)*R) := Nat.mul_le_mul_left _ hw
    _ = (A.card * (W/R+1))*R := by ring
    _ ≤ (R*(R*Q.card))*R := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

lemma sqMShortMultiple {N W R : ℕ} {a : ι → G} {s b : G}
    (hrN : R ≤ N)
    (hslow : (sqMPacket a s N W + sqMArm b N).card ≤ R*(sqMPacket a s N W).card) :
    ∃ n : ℕ, 0 < n ∧ n ≤ R ∧ n • b ∈ sqMPacket a s (2*N) (2*W) := by
  obtain ⟨n,hn,hle,x,hx,y,hy,he⟩ := sqMArmOverlap
    (d:=b) (card_pos.mpr ⟨_,sqMPacketZero _ _ _ _⟩) hslow
    (fun j hj => sqMArmMul _ (hj.trans hrN))
  exact ⟨n,hn,hle,he.symm ▸ sqMPacketDiff hx hy⟩

lemma sqMPricePacket {N W R : ℕ} {a : ι → G} {s : G} {A : Finset G}
    (hr : 0 < R) (hrN : R ≤ N) (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : ∀ b ∈ A, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card) :
    A.card * (W+1) ≤ R^3 * ((7^(Fintype.card ι)*7) * (sqMPacket a s N W).card) := by
  refine le_trans (sqMGridPrice (Q := sqMPacket a s (3*N) (3*W)) hr hs ht hroot ?_)
    (Nat.mul_le_mul_left _ (sqMPacketDilate a s N W 3))
  intro b hb
  obtain ⟨n,hn,hle,hmem⟩ := sqMShortMultiple hrN (hslow b hb)
  obtain ⟨p,hp,e,he,heq⟩ := sqMPacketSpec.mp hmem
  refine ⟨n,hn,hle,fun i hi => sqMPacketSpec.mpr ⟨p,fun j => ?_,e+↑(n*i),?_,?_⟩⟩
  · have := hp j
    omega
  · have hiR : n*i ≤ W := (Nat.mul_le_mul hle hi).trans (Nat.mul_div_le _ _)
    rw [abs_le] at he ⊢
    omega
  · rw [smul_add,heq,add_smul,Nat.cast_smul_eq_nsmul,mul_smul]
    abel

end



section
open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

lemma sqMPacketStep {k : ℕ} (a : Fin k → G) (s b : G) (N W : ℕ) :
    sqMPacket a s N W + sqMArm b N ⊆
    sqMPacket (Fin.cons (α:=fun _ => G) b a) s N W := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
  obtain ⟨p,hp,e,he,rfl⟩ := sqMPacketSpec.mp hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
  refine sqMPacketSpec.mpr ⟨Fin.cons (α:=fun _ => ℤ) f p, ?_, e,he,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using sqMIntSpec.mp hf
    | succ i => simpa using hp i
  · change (∑ i, p i • a i) + e • s + f • b =
      (∑ j, (Fin.cons (α:=fun _ => ℤ) f p j) • (Fin.cons (α:=fun _ => G) b a j)) + e • s
    rw [Fin.sum_univ_succ (n:=k)]
    simp only [Fin.cons_zero,Fin.cons_succ]
    abel

lemma sqMPacketMin {k : ℕ} (a : Fin k → G) (s : G) (N W : ℕ)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j) :
    W+1 ≤ (sqMPacket a s N W).card := by
  rw [← card_range (W+1)]
  refine card_le_card_of_injOn (fun i => i • s) ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact sqMPacketSpec.mpr ⟨0,by simp,i,by rw [abs_le]; omega,by simp⟩
  · intro i hi j hj
    exact ht i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

def sqMSlow (Ω : Set G) {k : ℕ} (a : Fin k → G) (s : G) (N W R : ℕ) : Prop :=
  (∀ i, a i ∈ Ω) ∧ ∀ b ∈ Ω, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card

lemma sqMGreedy {K R N W : ℕ} {Ω : Set G} {s : G}
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hmax : ∀ a : Fin K → G, (∀ i, a i ∈ Ω) →
      (sqMPacket a s N W).card < R^K * (W+1)) :
    ∃ k < K, ∃ a : Fin k → G, sqMSlow Ω a s N W R := by
  by_contra! h
  have hh : ∀ l ≤ K, ∃ a : Fin l → G, (∀ i, a i ∈ Ω) ∧
      R^l * (W+1) ≤ (sqMPacket a s N W).card := by
    intro l hl
    induction l with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      rw [pow_zero,one_mul]
      exact sqMPacketMin _ _ _ _ ht
    | succ k ih =>
      obtain ⟨a,ha,hc⟩ := ih (by omega)
      have hfast := h k hl a
      unfold sqMSlow at hfast
      have hfast := not_and.mp hfast ha
      push Not at hfast
      obtain ⟨b,hb,hb'⟩ := hfast
      refine ⟨Fin.cons (α:=fun _ => G) b a,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using hb
        | succ i => simpa using ha i
      · rw [pow_succ',mul_assoc]
        exact ((Nat.mul_le_mul_left _ hc).trans hb'.le).trans (card_le_card (sqMPacketStep a s b N W))
  obtain ⟨a,ha,hc⟩ := hh _ le_rfl
  exact (hmax a ha).not_ge hc

end



section
open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {k : ℕ}

noncomputable def sqMVol (a : Fin k → G) (s : G) (N W : ℕ) : ℝ :=
  (sqMPacket a s N W).card / ((W:ℝ)+1)

lemma sqMVolCancel (a : Fin k → G) (s : G) (N W : ℕ) :
    sqMVol a s N W * ((W:ℝ)+1) = ((sqMPacket a s N W).card:ℝ) :=
  div_mul_cancel₀ _ (by positivity)

lemma sqMVolMin (a : Fin k → G) (s : G) (N W : ℕ)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j) :
    1 ≤ sqMVol a s N W := by
  refine (le_div_iff₀ (by positivity : 0 < (W:ℝ)+1)).mpr ?_
  rw [one_mul]
  exact_mod_cast sqMPacketMin a s N W ht

lemma sqMVolNat {s : G} {a : Fin k → G} {N W i j : ℕ}
    (h : (i:ℝ)*sqMVol a s N W < j) : i*(sqMPacket a s N W).card < j*(W+1) := by
  have hh := mul_lt_mul_of_pos_right h (by positivity : 0 < (W:ℝ)+1)
  rw [mul_assoc, sqMVolCancel] at hh
  exact_mod_cast hh

lemma sqMVolGreedy {R N W K : ℕ} {Ω : Set G} {s : G}
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hmax : ∀ a : Fin K → G, (∀ i, a i ∈ Ω) → sqMVol a s N W < (R:ℝ)^K) :
    ∃ k < K, ∃ a : Fin k → G, sqMSlow Ω a s N W R := by
  apply sqMGreedy ht
  intro a ha
  have hh := (div_lt_iff₀ (show 0 < (W:ℝ)+1 by positivity)).mp (hmax _ ha)
  exact_mod_cast hh

lemma sqMChooseMode {v r : ℝ} {K : ℕ}
    (hv : 0 ≤ v) (hr : 0 < r) (hk : r * v < (K:ℝ)) :
    ∃ M : ℕ, M ≤ K ∧ (↑(M-1:ℕ):ℝ) ≤ r*v ∧ r*v < M :=
  ⟨⌊r*v⌋₊+1, Nat.succ_le_of_lt (Nat.floor_lt (by positivity) |>.mpr hk),
    by simpa using Nat.floor_le (show 0 ≤ r*v by positivity), by simpa using Nat.lt_floor_add_one (r*v)⟩

lemma sqMVolumeSize {R k B : ℕ} (hR : 8*(15^B) < R) (hk : k < B)
    {V : ℝ} (hv : 0 < V) {c : ℕ} (hc : c ≤ 15) :
    ((↑(8*(R^3*(c^k*c)):ℕ)):ℝ) * V < (R:ℝ)^4 * V := by
  have h1 : 8*(c^k*c) < R := by
    refine lt_of_le_of_lt ?_ hR
    rw [← pow_succ]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hc _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 15) hk))
  have hr : R > 0 := by omega
  apply mul_lt_mul_of_pos_right _ hv
  have hi := Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0 < R^3)
  exact_mod_cast (show 8*(R^3*(c^k*c)) < R^4 from by
    convert hi using 1 <;> ring)

end





section
open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMRel (a : ι → G) (s : G) (L W : ℕ) (u : ι → ℤ) : Prop :=
  (∀ i, |u i| ≤ (L:ℤ)) ∧ ∃ e : ℤ, |e| ≤ (W:ℤ) ∧ sqMForm a u + e • s = 0

noncomputable def sqMStrip (a : ι → G) (s : G) (N W L : ℕ) (ψ : (ι → ℤ) →+ ℝ) (M : ℝ) :
    Finset G :=
  ((sqMVec ι (2*N)).filter (fun p => |ψ p| ≤ 2*(L:ℝ)*M) ×ˢ sqMInt (3*W)).image
    (fun p => sqMForm a p.1 + p.2 • s)

lemma sqMStripSpec {a : ι → G} {s x : G} {N W L : ℕ} {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} :
    x ∈ sqMStrip a s N W L ψ M ↔
      ∃ p : ι → ℤ, (∀ i, |p i| ≤ 2*(N:ℤ)) ∧ |ψ p| ≤ 2*(L:ℝ)*M ∧
        ∃ e : ℤ, |e| ≤ 3*(W:ℤ) ∧ x = sqMForm a p + e • s := by
  simp [sqMStrip,sqMIntSpec,sqMVecSpec,eq_comm,and_assoc]

lemma sqMRelCompare {a : ι → G} {s : G} {A B : ℕ} {ψ : (ι → ℤ) →+ ℝ}
    (hψ : ∀ u, sqMRel a s A B u → ψ u = 0)
    {p q : ι → ℤ} {e f : ℤ} (heq : sqMForm a p + e • s = sqMForm a q + f • s)
    (hpq : ∀ i, |p i-q i| ≤ (A:ℤ)) (hef : |e-f| ≤ (B:ℤ)) :
    ψ p=ψ q := by
  rw [← sub_eq_zero,←map_sub]
  refine hψ _ ⟨hpq,e-f,hef,?_⟩
  rw [map_sub,sub_smul]
  rw [← sub_eq_zero] at heq
  convert heq using 1
  abel

lemma sqMScaledReturns {N W R J : ℕ} {a : ι → G} {s b : G}
    (hrN : R ≤ N) (hj : R*J*R ≤ N)
    (hslow : (sqMPacket a s N W + sqMArm b N).card ≤ R*(sqMPacket a s N W).card) :
    ∃ n : ℕ, 0 < n ∧ n ≤ R ∧ n • b ∈ sqMPacket a s (2*N) (2*W) ∧
      ∃ j : ℕ, J ≤ j ∧ j ≤ R*J ∧ j • (n • b) ∈ sqMPacket a s (2*N) (2*W) := by
  obtain ⟨n,hn,hle,hmem⟩ := sqMShortMultiple hrN hslow
  refine ⟨n,hn,hle,hmem,?_⟩
  have hh : ∀ r : ℕ, r ≤ R → r • (J • (n • b)) ∈ sqMArm b N := by
    intro r hr
    rw [← mul_smul,←mul_smul]
    exact sqMArmMul _ ((Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hle).trans hj)
  obtain ⟨r,hr,hr',x,hx,y,hy,he⟩ := sqMArmOverlap
    (card_pos.mpr ⟨_,sqMPacketZero _ _ _ _⟩) hslow hh
  refine ⟨r*J,Nat.le_mul_of_pos_left _ hr,Nat.mul_le_mul_right _ hr',?_⟩
  rw [mul_smul,he]
  exact sqMPacketDiff hx hy

lemma sqMScaledRestrict {N W R J L : ℕ} {a : ι → G} {s b : G}
    {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} (hj : 0 < J) (hn : N=J*L)
    (hψ : ∀ u, sqMRel a s ((10+2*(R*J))*N) ((10+2*(R*J))*W) u → ψ u = 0)
    (hM : ∀ u, (∀ i, |u i| ≤ (2*(N:ℤ))) → |ψ u| ≤ 2*(N:ℝ)*M)
    {p : ι → ℤ} {e : ℤ} (hp : ∀ i, |p i| ≤ 2*(N:ℤ)) (he : |e| ≤ 2*(W:ℤ))
    (hb : b = sqMForm a p + e • s)
    {j : ℕ} (hj1 : J ≤ j) (hj2 : j ≤ R*J)
    (hj3 : j • b ∈ sqMPacket a s (2*N) (2*W)) :
    |ψ p| ≤ 2*(L:ℝ)*M := by
  obtain ⟨q,hq,f,hf,heq⟩ := sqMPacketSpec.mp hj3
  push_cast at hq hf
  have heq' : sqMForm a (j • p) + (↑j * e) • s = sqMForm a q + f • s := by
    rw [map_nsmul,mul_smul,Nat.cast_smul_eq_nsmul,←smul_add,←hb,heq]
  have hbd (D : ℕ) (x y : ℤ) (hx : |x| ≤ 2*(D:ℤ)) (hy : |y| ≤ 2*(D:ℤ)) :
      |(j:ℤ)*x-y| ≤ (((10+2*(R*J))*D:ℕ):ℤ) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg j)]
    push_cast
    have := mul_le_mul (show (j:ℤ) ≤ ↑R*↑J by exact_mod_cast hj2)
      hx (abs_nonneg _) (by positivity)
    linarith
  have heqψ := sqMRelCompare hψ heq' (fun i => by
    simp only [Pi.smul_apply,nsmul_eq_mul]
    exact hbd _ _ _ (hp i) (hq i)) (hbd _ _ _ he hf)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<J)
  calc
    _ ≤ (j:ℝ)*|ψ p| := mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) (abs_nonneg _)
    _ = |ψ (j • p)| := by rw [map_nsmul,nsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ))]
    _ ≤ 2*(N:ℝ)*M := heqψ.symm ▸ hM q hq
    _ = _ := by rw [hn]; push_cast; ring

lemma sqMStripPrice {N W R J L : ℕ} {a : ι → G} {s : G} {A : Finset G}
    {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} (hj : 0 < J) (hn : N=J*L)
    (hψ : ∀ u, sqMRel a s ((10+2*(R*J))*N) ((10+2*(R*J))*W) u → ψ u = 0)
    (hM : ∀ u, (∀ i, |u i| ≤ (2*(N:ℤ))) → |ψ u| ≤ 2*(N:ℝ)*M)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N) (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : ∀ b ∈ A, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card) :
    A.card * (W+1) ≤ R^3 * (sqMStrip a s N W L ψ M).card := by
  apply sqMGridPrice hr hs ht hroot
  intro b hb
  obtain ⟨n,hn',hnr,hnb,j,hj1,hj2,hj3⟩ := sqMScaledReturns hrN hjN (hslow b hb)
  obtain ⟨p,hp,e,he,heq⟩ := sqMPacketSpec.mp hnb
  push_cast at hp he
  have hps := sqMScaledRestrict hj hn hψ hM hp he heq hj1 hj2 hj3
  refine ⟨n,hn',hnr,fun i hi => sqMStripSpec.mpr ⟨p,hp,hps,e+↑(n*i),?_,?_⟩⟩
  · have hiR : n*i ≤ W := (Nat.mul_le_mul hnr hi).trans (Nat.mul_div_le _ _)
    rw [abs_le] at he ⊢
    omega
  · rw [smul_add,heq,add_smul,Nat.cast_smul_eq_nsmul,mul_smul]
    abel

end





section
open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

lemma sqMShiftBound {J L N j : ℕ} (h : j < J) (hn : N=J*L)
    {x y : ℤ} (hx : |x| ≤ 2*(N:ℤ)) (hy : |y| ≤ 1) :
    |x + ((5*L*j:ℕ):ℤ)*y| ≤ 7*N := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((5*L*j:ℕ):ℤ))]
  have hh : 5*L*j ≤ 5*N := by
    rw [hn, mul_assoc, mul_comm L j]
    gcongr
  have := mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg (5*L*j))
  omega

lemma sqMShiftDisjoin {N W R J L : ℕ} {a : ι → G} {s : G}
    {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} (hl : 0 < L) (hn : N=J*L)
    (hψ : ∀ u, sqMRel a s ((16+2*(R*J))*N) ((16+2*(R*J))*W) u → ψ u = 0)
    (hm : 0 < M) {v : ι → ℤ} (hv : ∀ i, |v i| ≤ 1) (hvm : ψ v=M)
    {j k : ℕ} (hj : j < J) (hk : k < J) {x y : G}
    (hx : x ∈ sqMStrip a s N W L ψ M) (hy : y ∈ sqMStrip a s N W L ψ M)
    (he : x + (5*L*j) • sqMForm a v = y + (5*L*k) • sqMForm a v) :
    j = k := by
  obtain ⟨p,hp,hps,e,he',rfl⟩ := sqMStripSpec.mp hx
  obtain ⟨q,hq,hqs,f,hf,rfl⟩ := sqMStripSpec.mp hy
  have heq : sqMForm a (p+(5*L*j) • v) + e • s =
      sqMForm a (q+(5*L*k) • v) + f • s := by
    rw [map_add,map_nsmul,map_add,map_nsmul,add_right_comm _ _ (e • s), add_right_comm _ _ (f • s)]
    exact he
  have hh := sqMRelCompare hψ heq (by
    intro i
    simp only [Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul]
    have hp' := sqMShiftBound hj hn (hp i) (hv i)
    have hq' := sqMShiftBound hk hn (hq i) (hv i)
    refine (abs_sub _ _).trans ?_
    have hN : 16*N ≤ (16+2*(R*J))*N := by gcongr; omega
    omega) (by
      have hW : 16*W ≤ (16+2*(R*J))*W := by gcongr; omega
      exact (abs_sub _ _).trans (by omega))
  simp only [map_add,map_nsmul,hvm] at hh
  simp only [nsmul_eq_mul] at hh
  push_cast at hh
  rw [abs_le] at hps hqs
  have hpos : 0 < (L:ℝ)*M := by positivity
  rcases lt_trichotomy j k with h | h | h
  · have hlt : ((j:ℝ)+1) * (L*M) ≤ (k:ℝ)*(L*M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hpos.le
    exfalso
    linarith
  · exact h
  · have hlt : ((k:ℝ)+1) * (L*M) ≤ (j:ℝ)*(L*M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hpos.le
    exfalso
    linarith

lemma sqMShiftGain {N W R J L : ℕ} {a : ι → G} {s : G}
    {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} (hl : 0 < L) (hn : N=J*L)
    (hψ : ∀ u, sqMRel a s ((16+2*(R*J))*N) ((16+2*(R*J))*W) u → ψ u = 0)
    (hm : 0 < M) {v : ι → ℤ} (hv : ∀ i, |v i| ≤ 1) (hvm : ψ v=M) :
    J*(sqMStrip a s N W L ψ M).card ≤
      ((15^(Fintype.card ι)*15) * (sqMPacket a s N W).card) := by
  have hcard : ((range J) ×ˢ sqMStrip a s N W L ψ M).card ≤
      (sqMPacket a s (7*N) (7*W)).card := by
    refine card_le_card_of_injOn (fun p : ℕ × G => p.2 + (5*L*p.1) • sqMForm a v) ?_ ?_
    · rintro ⟨j,x⟩ hx
      simp only [mem_coe,mem_product,mem_range] at hx
      obtain ⟨p,hp,_,e,he,rfl⟩ := sqMStripSpec.mp hx.2
      refine sqMPacketSpec.mpr ⟨p+(5*L*j) • v,fun i => ?_,e,by omega,?_⟩
      · simp only [Pi.add_apply,Pi.smul_apply]
        simp only [nsmul_eq_mul]
        push_cast
        simpa using sqMShiftBound hx.1 hn (hp i) (hv i)
      · rw [map_add,map_nsmul]
        dsimp
        abel
    · rintro ⟨j,x⟩ hx ⟨k,y⟩ hy he
      simp only [mem_coe,mem_product,mem_range] at hx hy
      have hh := sqMShiftDisjoin hl hn hψ hm hv hvm hx.1 hy.1 hx.2 hy.2 he
      subst k
      exact Prod.ext rfl (add_right_cancel he)
  rw [card_product,card_range] at hcard
  exact hcard.trans (sqMPacketDilate _ _ _ _ 7)

lemma sqMShiftFull {N W R J L : ℕ} {a : ι → G} {s : G} {A : Finset G}
    {ψ : (ι → ℤ) →+ ℝ} {M : ℝ} (hl : 0 < L) (hj : 0 < J) (hn : N=J*L)
    (hψ : ∀ u, sqMRel a s ((16+2*(R*J))*N) ((16+2*(R*J))*W) u → ψ u = 0)
    (hm : 0 < M) {v : ι → ℤ} (hv : ∀ i, |v i| ≤ 1) (hvm : ψ v=M)
    (hM : ∀ u, (∀ i, |u i| ≤ (2*(N:ℤ))) → |ψ u| ≤ 2*(N:ℝ)*M)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N) (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : ∀ b ∈ A, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card) :
    J*(A.card * (W+1)) ≤ R^3 * ((15^(Fintype.card ι)*15) * (sqMPacket a s N W).card) := by
  have hweak : ∀ u, sqMRel a s ((10+2*(R*J))*N) ((10+2*(R*J))*W) u → ψ u = 0 := by
    rintro u ⟨h,e,he,h0⟩
    refine hψ u ⟨fun i => (h i).trans ?_,e,he.trans ?_,h0⟩
    · gcongr; omega
    · gcongr; omega
  have hh := sqMStripPrice hj hn hweak hM hr hrN hjN hs ht hroot hslow
  refine (Nat.mul_le_mul_left J hh).trans ?_
  rw [mul_left_comm J]
  exact Nat.mul_le_mul_left _ (sqMShiftGain hl hn hψ hm hv hvm)

end





section
open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMEmbed (ι : Type) : (ι → ℤ) →+ (ι → ℝ) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def sqMRealRows (a : ι → G) (s : G) (D E : ℕ) : Set (ι → ℝ) :=
  sqMEmbed ι '' {u | sqMRel a s D E u}

lemma sqMDualSum (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp [smul_eq_mul]

lemma sqMDualWitness {f : (ι → ℝ) →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ (M : ℝ) (v : ι → ℤ), 0 < M ∧ (∀ i, |v i| ≤ 1) ∧ f (sqMEmbed ι v) = M ∧
        ∀ (N : ℕ) (u : ι → ℤ), (∀ i, |u i| ≤ 2*(N:ℤ)) →
        |f (sqMEmbed ι u)| ≤ 2*(N:ℝ)*M := by
  let c : ι → ℝ := fun i => f (Pi.single i 1)
  let v : ι → ℤ := fun i => if c i < 0 then -1 else 1
  refine ⟨∑ i, |c i|, v, ?_, ?_, ?_, ?_⟩
  · have hc : ∃ i, c i ≠ 0 := by
      by_contra! h
      apply hf
      apply LinearMap.ext
      intro x
      rw [sqMDualSum]
      exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h i)
    obtain ⟨i,hi⟩ := hc
    exact sum_pos' (fun j _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hi⟩
  · intro i
    dsimp [v]
    split <;> simp
  · rw [sqMDualSum]
    apply sum_congr rfl
    intro i _
    change (↑(v i):ℝ) * c i = |c i|
    dsimp [v]
    split
    · next h => simp [abs_of_neg h]
    · next h => simp [abs_of_nonneg (le_of_not_gt h)]
  · intro N u hu
    rw [sqMDualSum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      change |(↑(u i):ℝ)| ≤ _
      exact_mod_cast hu i) (abs_nonneg _)

lemma sqMFullRank {N W R J L : ℕ} {a : ι → G} {s : G} {A : Finset G}
    (hl : 0 < L) (hj : 0 < J) (hn : N=J*L)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N) (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : ∀ b ∈ A, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card)
    (hspread : R^3 * ((15^(Fintype.card ι)*15) * (sqMPacket a s N W).card) <
      J*(A.card * (W+1))) :
    Submodule.span ℝ (sqMRealRows a s ((16+2*(R*J))*N) ((16+2*(R*J))*W)) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨M,v,hM,hv,hvm,hb⟩ := sqMDualWitness hf
  let ψ := f.toAddMonoidHom.comp (sqMEmbed ι)
  have hψ : ∀ u, sqMRel a s ((16+2*(R*J))*N) ((16+2*(R*J))*W) u → ψ u = 0 := by
    intro u hu
    exact hker (Submodule.subset_span (show sqMEmbed ι u ∈
       sqMRealRows a s _ _ from ⟨u,hu,rfl⟩))
  exact hspread.not_ge (sqMShiftFull hl hj hn hψ hM hv hvm (hb N) hr hrN hjN hs ht hroot hslow)

end



section
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G]

lemma sqMRelationMatrix {D E : ℕ} {a : ι → G} {s : G}
    (hspan : Submodule.span ℝ (sqMRealRows a s D E) = ⊤) :
    ∃ B : Matrix ι ι ℤ, B.det ≠ 0 ∧ ∀ j, sqMRel a s D E (B j) := by
  obtain ⟨t,ht,hcard,_,hind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (sqMRealRows a s D E)
  rw [hspan,finrank_top, Module.finrank_pi] at hcard
  let e : ι ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hcard])
  have hrow : ∀ i, ∃ u, sqMRel a s D E u ∧ sqMEmbed ι u = (e i).val :=
    fun i => ht (e i).property
  choose b hr he using hrow
  let B : Matrix ι ι ℤ := Matrix.of b
  refine ⟨B, ?_, hr⟩
  let f := Int.castRingHom ℝ
  have heq : (f.mapMatrix B).row = (fun i => (e i).val) := by
    funext i
    exact he i
  have hi : LinearIndependent ℝ (f.mapMatrix B).row := by
    rw [heq]
    exact hind.linearIndependent.comp e e.injective
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hi)).ne_zero
  rw [← RingHom.map_det] at hdet
  exact fun h => hdet (by rw [h,map_zero])

def sqMDetBound (k D : ℕ) : ℕ := k.factorial * (D+1)^k

lemma sqMDetLe {D : ℕ} (B : Matrix ι ι ℤ)
    (hB : ∀ i j, |B i j| ≤ D+1) :
    |B.det| ≤ (sqMDetBound (Fintype.card ι) D:ℤ) := by
  rw [Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ((D:ℤ)+1) ^ Fintype.card ι := by
      refine sum_le_sum fun σ _ => ?_
      have hs : |((Equiv.Perm.sign σ:ℤˣ):ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Units.smul_def, smul_eq_mul, abs_mul, hs, one_mul, Finset.abs_prod]
      simpa using (Finset.prod_le_prod₀ (s:=univ) (f:=fun i => |B (σ i) i|)
        (g:=fun _ => ((D:ℤ)+1)) (fun _ _ => abs_nonneg _) (fun i _ => hB _ i))
    _ = _ := by simp [sqMDetBound, Fintype.card_perm]

lemma sqMAdjLe {D : ℕ} {B : Matrix ι ι ℤ}
    (hB : ∀ i j, |B i j| ≤ (D:ℤ)) (i j : ι) :
    |B.adjugate i j| ≤ (sqMDetBound (Fintype.card ι) D:ℤ) := by
  rw [Matrix.adjugate_apply]
  refine sqMDetLe _ (fun x y => ?_)
  rw [Matrix.updateRow_apply, Pi.single_apply]
  have := hB x y
  split_ifs <;> first | omega | simp only [abs_one,abs_zero]; omega
end





section
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G]

lemma sqMFormSum (a : ι → G) (v : ι → ℤ) :
    sqMForm a v = ∑ i, v i • a i := rfl

lemma sqMRowReduction (a : ι → G) (B : Matrix ι ι ℤ) (i : ι) :
    ∑ j, B.adjugate i j • sqMForm a (B j) = B.det • a i := by
  simp only [sqMFormSum, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul,
    Matrix.smul_apply, Matrix.one_apply]
  simp [ite_smul]

lemma sqMLinearBound {P Q : ℕ} {u v : ι → ℤ}
    (hu : ∀ i, |u i| ≤ (P:ℤ)) (hv : ∀ i, |v i| ≤ (Q:ℤ)) :
    |∑ i, u i * v i| ≤ ((Fintype.card ι * P * Q:ℕ):ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (P:ℤ)*Q := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

lemma sqMGeneratorBound {a : ι → G} {s : G} {D E : ℕ} {B : Matrix ι ι ℤ}
    (hB : ∀ j, sqMRel a s D E (B j)) :
    ∀ i, ∃ d : ℤ, |d| ≤ ((Fintype.card ι * sqMDetBound (Fintype.card ι) D * E:ℕ):ℤ) ∧
        B.det • a i = d • s := by
  intro i
  choose e he hrow using fun j => (hB j).2
  refine ⟨-(∑ j, B.adjugate i j * e j),?_,?_⟩
  · rw [abs_neg]
    exact sqMLinearBound (sqMAdjLe (fun j => (hB j).1) i) he
  rw [← sqMRowReduction, neg_smul, sum_smul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [eq_neg_of_add_eq_zero_left (hrow j), smul_neg, smul_smul]

lemma sqMScaledForm {a : ι → G} {s : G} {v p : ι → ℤ} {D : ℤ}
    (hgen : ∀ i, D • a i = v i • s) :
    D • sqMForm a p = (∑ i, p i * v i) • s := by
  rw [sqMFormSum, smul_sum, sum_smul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [smul_comm, hgen, smul_smul]

def sqMError (k D E N W : ℕ) : ℕ :=
  k * (2*N) * (k * sqMDetBound k D * E) + sqMDetBound k D * (2*W)

lemma sqMScaledError [DecidableEq G] {a : ι → G} {s x : G} {D E N W : ℕ} {B : Matrix ι ι ℤ}
    (hB : ∀ j, sqMRel a s D E (B j)) (hx : x ∈ sqMPacket a s (2*N) (2*W)) :
    ∃ r : ℤ, |r| ≤ (sqMError (Fintype.card ι) D E N W:ℤ) ∧ B.det • x = r • s := by
  choose v hv hgen using sqMGeneratorBound hB
  obtain ⟨p,hp,e,he,rfl⟩ := sqMPacketSpec.mp hx
  refine ⟨(∑ i, p i * v i) + B.det * e,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    unfold sqMError
    rw [Nat.cast_add, Nat.cast_mul (sqMDetBound _ _), abs_mul]
    exact add_le_add (sqMLinearBound hp hv)
      (mul_le_mul (sqMDetLe B (fun i j => by have := (hB i).1 j; omega))
        he (abs_nonneg _) (by positivity))
  · rw [smul_add, sqMScaledForm hgen, smul_smul, add_smul]
end




section
open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMPhaseRelation (Ω : Set G) (s : G) (R P H : ℕ) : Prop :=
  ∀ b ∈ Ω, ∃ n : ℕ, 0 < n ∧ n ≤ R ∧
    ∃ r : ℤ, |r| ≤ (H:ℤ) ∧ (P*n) • b = r • s

omit [DecidableEq G] in
lemma sqMPosDenom {s x : G} {D e : ℤ} {H : ℕ} (he : |e| ≤ (H:ℤ))
    (h : D • x = e • s) :
    ∃ r : ℤ, |r| ≤ (H:ℤ) ∧ D.natAbs • x = r • s := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 D with hd | hd
  · exact ⟨e,he, by rw [abs_of_nonneg hd, h]⟩
  · exact ⟨-e,by rwa [abs_neg], by rw [abs_of_nonpos hd, neg_smul,h,neg_smul]⟩

lemma sqMFiniteFromSpan {N W R D E : ℕ} {a : ι → G} {s : G} {Ω : Set G}
    (hrN : R ≤ N)
    (hslow : ∀ b ∈ Ω, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card)
    (hspan : Submodule.span ℝ (sqMRealRows a s D E) = ⊤) :
    ∃ P : ℕ, 0 < P ∧ P ≤ sqMDetBound (Fintype.card ι) D ∧
      sqMPhaseRelation Ω s R P (sqMError (Fintype.card ι) D E N W) := by
  obtain ⟨B,hdet,hB⟩ := sqMRelationMatrix hspan
  refine ⟨B.det.natAbs, Int.natAbs_pos.mpr hdet, ?_, ?_⟩
  · have := sqMDetLe (D:=D) B (fun i j => by have := (hB i).1 j; omega)
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  · intro b hb
    obtain ⟨n,hn,hle,hmem⟩ := sqMShortMultiple hrN (hslow b hb)
    obtain ⟨r, hr, he⟩ := sqMScaledError hB hmem
    refine ⟨n,hn,hle,?_⟩
    simp only [mul_smul]
    exact sqMPosDenom hr he

lemma sqMFinitePhases {N W R J L : ℕ} {a : ι → G} {s : G} {A : Finset G} {Ω : Set G}
    (hl : 0 < L) (hj : 0 < J) (hn : N=J*L)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N) (hs : sqMSeparated s W A)
    (hA : ↑A ⊆ Ω)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : ∀ b ∈ Ω, (sqMPacket a s N W + sqMArm b N).card ≤
         R*(sqMPacket a s N W).card)
    (hspread : R^3 * ((15^(Fintype.card ι)*15) * (sqMPacket a s N W).card) <
      J*(A.card * (W+1))) :
    ∃ P : ℕ, 0 < P ∧ P ≤ sqMDetBound (Fintype.card ι) ((16+2*(R*J))*N) ∧
      sqMPhaseRelation Ω s R P
        (sqMError (Fintype.card ι) ((16+2*(R*J))*N) ((16+2*(R*J))*W) N W) :=
  sqMFiniteFromSpan hrN hslow (sqMFullRank hl hj hn hr hrN hjN hs ht hroot
    (fun b hb => hslow b (hA hb)) hspread)

end



section
open Finset
open scoped Classical

variable {X : Type} [AddCommGroup X]

def sqMLabel (L : X →+ ℤ) (z : UnitAddCircle) : X →+ UnitAddCircle where
  toFun x := L x • z
  map_zero' := by simp
  map_add' x y := by rw [map_add,add_smul]

lemma sqMLabelApply (L : X →+ ℤ) (z : UnitAddCircle) (x : X) :
    sqMLabel L z x = L x • z := rfl

lemma sqMTorsionLabel {L : X →+ ℤ} (hL : Function.Surjective L)
    {b : X →+ UnitAddCircle} {n : ℕ} (hc : Nat.Coprime n (Nat.card L.ker))
    (hb : n • b = 0) : ∃ z : UnitAddCircle, n • z = 0 ∧ b = sqMLabel L z := by
  obtain ⟨ψ,hψ,_⟩ := SqTwFactor L hL b (fun x =>
    (AddMonoidHom.nsmul_apply b n x).symm.trans (DFunLike.congr_fun hb x)) hc
  obtain ⟨x,hx⟩ := hL 1
  refine ⟨ψ 1, ?_, ?_⟩
  · rw [← hx, ← AddMonoidHom.comp_apply, hψ, ← AddMonoidHom.nsmul_apply, hb]
    rfl
  · rw [← hψ]
    apply AddMonoidHom.ext
    intro x
    exact AddMonoidHom.apply_int _ _ _

noncomputable def sqMRoots (n : ℕ) : Finset UnitAddCircle :=
  (range n).image fun m : ℕ => (((m:ℝ) / n * 1 : ℝ) : UnitAddCircle)

lemma sqMRootSpec {n : ℕ} (hn : 0 < n) {z : UnitAddCircle} :
    z ∈ sqMRoots n ↔ n • z = 0 := by
  simp only [sqMRoots,mem_image,mem_range,AddCircle.nsmul_eq_zero_iff (p:=(1:ℝ)) hn]

lemma sqMRootsBound {L : X →+ ℤ} (hL : Function.Surjective L)
    {R : ℕ} (hr : SqTwRough R (Nat.card L.ker)) :
    sqMRootBound R (X →+ UnitAddCircle) := by
  intro n hn hle c B hB
  rcases B.eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  have hs : B ⊆ (sqMRoots n).image (fun z => sqMLabel L z + b) := by
    intro a ha
    obtain ⟨z,hz,he⟩ := sqMTorsionLabel hL (hr n hn hle)
      (b:=a-b) (by rw [smul_sub,hB a ha,hB b hb,sub_self])
    exact mem_image.mpr ⟨z,(sqMRootSpec hn).mpr hz,by rw [← he, sub_add_cancel]⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_image_le.trans (card_range _).le))

lemma sqMScalarInj {L : X →+ ℤ} (hL : Function.Surjective L)
    {W : ℕ} {u : ℝ} (hu : 0 < u) (hW : (W:ℝ)*u < 1)
    (i j : ℕ) (hi : i ≤ W) (hj : j ≤ W)
    (he : i • sqMLabel L (u : UnitAddCircle) = j • sqMLabel L (u : UnitAddCircle)) :
    i=j := by
  obtain ⟨x,hx⟩ := hL 1
  have hh := DFunLike.congr_fun he x
  simp only [AddMonoidHom.nsmul_apply,sqMLabelApply,hx,one_smul,
    ← AddCircle.coe_nsmul,nsmul_eq_mul] at hh
  have hz : ((((i:ℝ)*u-j*u):ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hh, sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul, mul_one] at hm
  have hib : (i:ℝ)*u < 1 := lt_of_le_of_lt (by gcongr) hW
  have hjb : (j:ℝ)*u < 1 := lt_of_le_of_lt (by gcongr) hW
  have hzn : -1 < m ∧ m < 1 := by
    have hl : (-1:ℝ) < (m:ℝ) := by linarith [show 0 ≤ (i:ℝ)*u by positivity]
    have hr : (m:ℝ) < 1 := by linarith [show 0 ≤ (j:ℝ)*u by positivity]
    exact_mod_cast And.intro hl hr
  rw [show m=0 by omega, Int.cast_zero] at hm
  exact_mod_cast mul_right_cancel₀ hu.ne' (sub_eq_zero.mp hm.symm)
end



section
open Finset
open scoped Classical

variable {X : Type} [AddCommGroup X]

lemma sqMScalarDivide {n : ℕ} (hn : 0 < n) {r : ℤ} {u : ℝ} (L : X →+ ℤ) :
    n • sqMLabel L ((r*u/n:ℝ) : UnitAddCircle) =
      r • sqMLabel L (u : UnitAddCircle) := by
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.zsmul_apply,
    sqMLabelApply, ← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, zsmul_eq_mul]
  congr 1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

def sqMRationalLabel (L : X →+ ℤ) (Ω : Set (X →+ UnitAddCircle))
    (R P : ℕ) (E : ℝ) : Prop :=
  ∀ b ∈ Ω, ∃ (n : ℕ) (z : UnitAddCircle) (ε : ℝ), 0 < n ∧ n ≤ R ∧
    (P*n) • z = 0 ∧ |ε| ≤ E ∧
      ∀ x, b x = L x • z + (((L x:ℝ)*ε:ℝ) : UnitAddCircle)

lemma sqMPhaseToLabel {L : X →+ ℤ} (hL : Function.Surjective L)
    {R P H : ℕ} {u : ℝ} (hu : 0 < u) (hp : 0 < P)
    (hr : SqTwRough (P*R) (Nat.card L.ker)) {Ω : Set (X →+ UnitAddCircle)}
    (hrel : sqMPhaseRelation Ω (sqMLabel L (u : UnitAddCircle)) R P H) :
    sqMRationalLabel L Ω R P (H*u) := by
  intro b hb
  obtain ⟨n,hn,hle,r,habs,he⟩ := hrel b hb
  have hpn := Nat.mul_pos hp hn
  let ε := (r:ℝ)*u/(↑(P*n:ℕ):ℝ)
  have heps : |ε| ≤ H*u := by
    unfold ε
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (P*n) : (0:ℝ) ≤ ↑(P*n:ℕ)),abs_mul,abs_of_pos hu]
    refine le_trans (div_le_self (by positivity) (by exact_mod_cast hpn)) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast habs) hu.le
  let f := sqMLabel L (ε : UnitAddCircle)
  have hzero : (P*n) • (b-f) = 0 := by
    rw [smul_sub,he]
    exact sub_eq_zero.mpr (sqMScalarDivide hpn L).symm
  obtain ⟨z,hz,hf⟩ := sqMTorsionLabel hL (hr _ hpn (Nat.mul_le_mul_left P hle)) hzero
  refine ⟨n,z,ε,hn,hle,hz,heps,?_⟩
  intro x
  rw [sub_eq_iff_eq_add.mp hf,AddMonoidHom.add_apply]
  simp only [f,sqMLabelApply,←AddCircle.coe_zsmul,zsmul_eq_mul]

lemma sqMPhasePointwise {L : X →+ ℤ} {b : X →+ UnitAddCircle}
    {z : UnitAddCircle} {E ε δ : ℝ} (he : |ε| ≤ E)
    (hb : ∀ x, b x = L x • z + (((L x:ℝ)*ε:ℝ) : UnitAddCircle))
    {x : X} (hx : |(L x:ℝ)| * E ≤ δ) (hd : δ ≤ 1/2) :
    ‖b x - L x • z‖ ≤ δ := by
  rw [hb, add_sub_cancel_left]
  have hle : |(L x:ℝ)*ε| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans hx
  rwa [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hle.trans hd)]

end


section

open Finset
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] {Ω I : Type*}


noncomputable def SqTrFourier (S : Finset I) (f : I → G) (χ : G →+ UnitAddCircle) : ℂ :=
  ∑ x ∈ S, SqTrExp (χ (f x))

lemma SqTrFourier_bound (S : Finset I) (f : I → G) (χ : G →+ UnitAddCircle) :
    ‖SqTrFourier S f χ‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [SqTrExp_norm]

lemma SqTrExp_sum (S : Finset I) (f : I → UnitAddCircle) :
    SqTrExp (∑ x ∈ S, f x) = ∏ x ∈ S, SqTrExp (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S h ih => rw [sum_insert h, prod_insert h, SqTrExp_add, ih]

lemma SqTrFourier_power (X : Finset G) (χ : G →+ UnitAddCircle) (r : ℕ) :
    SqTrFourier X id χ ^ r =
      SqTrFourier (Fintype.piFinset fun _ : Fin r => X) (fun u => ∑ i, u i) χ := by
  simp only [SqTrFourier, sum_pow', id_eq, map_sum, SqTrExp_sum]

lemma SqTrFourier_sq_mul (S : Finset I) (f : I → G) (χ : G →+ UnitAddCircle) (z : G) :
    ((‖SqTrFourier S f χ‖ ^ 2 : ℝ) : ℂ) * SqTrExp (χ z) =
      ∑ x ∈ S, ∑ y ∈ S, SqTrExp (χ (f x + z - f y)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, SqTrFourier, map_sum, sum_mul_sum,
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg, map_add χ, map_neg χ, map_add χ, SqTrExp_add, SqTrExp_neg, SqTrExp_add]
  ring

lemma SqTrFourier_moment (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (S : Finset I) (f : I → G) (z : G) :
    (∑ a ∈ A, ((‖SqTrFourier S f (χ a)‖ ^ 2 : ℝ) : ℂ) * SqTrExp (χ a z)) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, SqTrExp (χ a (f x + z - f y)) := by
  simp_rw [SqTrFourier_sq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma SqTrFourier_vanish (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (S : Finset I) (f : I → G) (z : G)
    (horth : ∀ x ∈ S, ∀ y ∈ S, ∑ a ∈ A, SqTrExp (χ a (f x + z - f y)) = 0) :
    ∑ a ∈ A, ((‖SqTrFourier S f (χ a)‖ ^ 2 : ℝ) : ℂ) * SqTrExp (χ a z) = 0 := by
  rw [SqTrFourier_moment]
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => horth x hx y hy


lemma SqTrFourier_energy [DecidableEq G] (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (S : Finset I) (f : I → G)
    (horth : ∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → ∑ a ∈ A, SqTrExp (χ a (f x - f y)) = 0) :
    ∑ a ∈ A, ‖SqTrFourier S f (χ a)‖ ^ 2 =
      (A.card : ℝ) * ∑ x ∈ S, ((S.filter fun y => f y = f x).card : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  have h := SqTrFourier_moment A χ S f 0
  simp only [map_zero, SqTrExp_zero, mul_one, add_zero] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  calc
    _ = ∑ y ∈ S, if f y = f x then (A.card : ℂ) else 0 := by
      refine sum_congr rfl fun y hy => ?_
      split_ifs with hxy
      · simp [hxy]
      · exact horth x hx y hy (Ne.symm hxy)
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, Complex.ofReal_natCast, mul_comm]

lemma SqTrFourier_parseval (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (X : Finset G)
    (horth : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0) :
    ∑ a ∈ A, ‖SqTrFourier X id (χ a)‖ ^ 2 = (A.card : ℝ) * X.card := by
  classical
  rw [SqTrFourier_energy A χ X id horth]
  congr 1
  calc
    _ = ∑ _x ∈ X, (1 : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      have he : (X.filter fun y => id y = id x) = {x} := by
        ext u
        simp only [mem_filter, id_eq, mem_singleton]
        exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩
      rw [he, card_singleton, Nat.cast_one]
    _ = _ := by simp


lemma SqTr_collision_lower {D : Type*} [DecidableEq D] (S : Finset I) (f : I → D) (U : Finset D)
    (hf : ∀ x ∈ S, f x ∈ U) :
    (S.card : ℝ)^2 ≤ (U.card : ℝ) * ∑ x ∈ S, ((S.filter fun y => f y = f x).card : ℝ) := by
  let c : D → ℝ := fun z => ((S.filter fun y => f y = z).card : ℝ)
  have hc : ∑ z ∈ U, c z = (S.card : ℝ) := by
    dsimp [c]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem hf]
  have hs : ∑ z ∈ U, c z ^ 2 = ∑ x ∈ S, c (f x) := by
    rw [← sum_fiberwise_of_maps_to' hf c]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_const, nsmul_eq_mul, pow_two]
  change _ ≤ (U.card : ℝ) * ∑ x ∈ S, c (f x)
  rw [← hs, ← hc]
  exact sq_sum_le_card_mul_sum_sq

lemma SqTrFourier_lower (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (S : Finset I) (f : I → G) (U : Finset G) (hf : ∀ x ∈ S, f x ∈ U)
    (horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0) :
    (A.card : ℝ) * (S.card : ℝ)^2 ≤
      (U.card : ℝ) * ∑ a ∈ A, ‖SqTrFourier S f (χ a)‖ ^ 2 := by
  classical
  rw [SqTrFourier_energy A χ S f (fun x hx y hy =>
    horth _ (hf x hx) _ (hf y hy)), mul_left_comm (U.card : ℝ)]
  exact mul_le_mul_of_nonneg_left (SqTr_collision_lower S f U hf) (by positivity)


noncomputable def SqTrMass (X : Finset G) (r : ℕ) (χ : G →+ UnitAddCircle) : ℝ :=
  (‖SqTrFourier X id χ‖ ^ r) ^ 2

lemma SqTrMass_nonneg (X : Finset G) (r : ℕ) (χ : G →+ UnitAddCircle) :
    0 ≤ SqTrMass X r χ := sq_nonneg _

lemma SqTrMass_lower (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (X U : Finset G) (r : ℕ) (hf : ∀ f : Fin r → G, (∀ i, f i ∈ X) → ∑ i, f i ∈ U)
    (horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0) :
    (A.card : ℝ) * ((X.card : ℝ)^r)^2 ≤ (U.card : ℝ) * ∑ a ∈ A, SqTrMass X r (χ a) := by
  have h := SqTrFourier_lower A χ (Fintype.piFinset fun _ : Fin r => X)
    (fun u => ∑ i, u i) U (fun u hu => hf u (Fintype.mem_piFinset.mp hu)) horth
  simpa only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    ← SqTrFourier_power, norm_pow, SqTrMass] using h

lemma SqTrMass_vanish (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (X U : Finset G) (r : ℕ) (hf : ∀ f : Fin r → G, (∀ i, f i ∈ X) → ∑ i, f i ∈ U)
    (z : G)
    (horth : ∀ x ∈ U, ∀ y ∈ U, ∑ a ∈ A, SqTrExp (χ a (x + z - y)) = 0) :
    ∑ a ∈ A, (SqTrMass X r (χ a) : ℂ) * SqTrExp (χ a z) = 0 := by
  have h := SqTrFourier_vanish A χ (Fintype.piFinset fun _ : Fin r => X)
    (fun u => ∑ i, u i) z (fun x hx y hy => horth _ (hf x (Fintype.mem_piFinset.mp hx))
      _ (hf y (Fintype.mem_piFinset.mp hy)))
  simpa only [← SqTrFourier_power, norm_pow, SqTrMass] using h

end


section

open Finset


structure SqTrLaw where
  ι : Type
  samples : Finset ι
  good : Finset ι
  w : ι → ℝ
  subset : good ⊆ samples
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a ∈ samples, w a = 1

noncomputable def SqTrLaw.prob (P : SqTrLaw) (S : Finset P.ι) : ℝ := ∑ a ∈ S, P.w a

noncomputable def SqTrLaw.moment (P : SqTrLaw) (f : P.ι → UnitAddCircle) : ℂ :=
  ∑ a ∈ P.samples, (P.w a : ℂ) * SqTrExp (f a)

lemma SqTrLaw.prob_nonneg (P : SqTrLaw) (S : Finset P.ι) : 0 ≤ P.prob S :=
  sum_nonneg fun a _ => P.nonneg a

lemma SqTrLaw.prob_le (P : SqTrLaw) {S T : Finset P.ι} (h : S ⊆ T) :
    P.prob S ≤ P.prob T := sum_le_sum_of_subset_of_nonneg h (fun a _ _ => P.nonneg a)

lemma SqTrLaw.prob_compl (P : SqTrLaw) [DecidableEq P.ι] {S : Finset P.ι}
    (h : S ⊆ P.samples) : P.prob (P.samples \ S) = 1 - P.prob S := by
  rw [SqTrLaw.prob, sum_sdiff_eq_sub h, P.total]
  rfl



lemma SqTrLaw.moment_ne_zero (P : SqTrLaw) (hg : 3 / 4 ≤ P.prob P.good)
    (f : P.ι → UnitAddCircle) (hf : ∀ a ∈ P.good, ‖f a‖ ≤ 1 / 16) :
    P.moment f ≠ 0 := by
  classical
  let g (a : P.ι) := ((P.w a : ℂ) * SqTrExp (f a)).re
  have good : P.prob P.good * (1 / 2) ≤ ∑ a ∈ P.good, g a := by
    rw [SqTrLaw.prob, sum_mul]
    refine sum_le_sum fun a ha => ?_
    have he := (SqTr_chord_upper (f a)).trans (mul_le_mul_of_nonneg_left (hf a ha) (by norm_num))
    have hr := Complex.re_le_norm (1 - SqTrExp (f a))
    rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at hr
    dsimp [g]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (by linarith only [he, hr]) (P.nonneg _)
  have bad : P.prob (P.samples \ P.good) * (-1) ≤ ∑ a ∈ P.samples \ P.good, g a := by
    rw [SqTrLaw.prob, sum_mul]
    refine sum_le_sum fun a _ => ?_
    have hr := Complex.re_le_norm (-SqTrExp (f a))
    rw [norm_neg, SqTrExp_norm, Complex.neg_re] at hr
    dsimp [g]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr]) (P.nonneg _)
  rw [P.prob_compl P.subset] at bad
  have hp : 0 < (P.moment f).re := by
    rw [SqTrLaw.moment, Complex.re_sum]
    change 0 < ∑ a ∈ P.samples, g a
    rw [← sum_sdiff P.subset]
    linarith only [good, bad, hg]
  intro h
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

variable {G : Type*} [AddCommGroup G] {Ω : Type}

lemma SqTrMass_half {X : Finset G} {r : ℕ} {χ : G →+ UnitAddCircle}
    (h : ‖SqTrFourier X id χ‖ ≤ (X.card : ℝ) / 2) :
    SqTrMass X (r + 1) χ ≤ (((X.card : ℝ) / 2)^r)^2 * ‖SqTrFourier X id χ‖ ^ 2 := by
  rw [SqTrMass, pow_succ _ r, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h _) _) (sq_nonneg _)


lemma SqTr_tail_arithmetic {u x a b s ε : ℝ} {r : ℕ}
    (hu : 0 < u) (hx : 0 ≤ x) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hrel : u ≤ ε * ((2 : ℝ)^r)^2 * x)
    (hden : a * (x^(r+1))^2 ≤ u * s)
    (hnum : b ≤ ((x / 2)^r)^2 * (a * x)) : b ≤ ε * s := by
  apply le_of_mul_le_mul_left _ hu
  calc
    _ ≤ u * (((x / 2)^r)^2 * (a * x)) := mul_le_mul_of_nonneg_left hnum hu.le
    _ ≤ ε * (2^r)^2 * x * (((x / 2)^r)^2 * (a * x)) :=
      mul_le_mul_of_nonneg_right hrel (by positivity)
    _ = ε * (a * (x^(r+1))^2) := by
      rw [div_pow, pow_succ]
      field_simp
      ring
    _ ≤ ε * (u * s) := mul_le_mul_of_nonneg_left hden hε
    _ = u * (ε * s) := mul_left_comm _ _ _

lemma SqTrMass_tail (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle)
    (X U : Finset G) (r : ℕ)
    (hu : U.Nonempty) (hx : X ⊆ U)
    (hf : ∀ f : Fin (r + 1) → G, (∀ i, f i ∈ X) → ∑ i, f i ∈ U)
    (horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : (U.card : ℝ) ≤ ε * ((2 : ℝ)^r)^2 * X.card)
    (bad : Finset Ω) (hb : bad ⊆ A)
    (hbad : ∀ a ∈ bad, ‖SqTrFourier X id (χ a)‖ ≤ (X.card : ℝ) / 2) :
    ∑ a ∈ bad, SqTrMass X (r + 1) (χ a) ≤ ε * ∑ a ∈ A, SqTrMass X (r + 1) (χ a) := by
  have hden := SqTrMass_lower A χ X U (r + 1) hf horth
  refine SqTr_tail_arithmetic (by exact_mod_cast hu.card_pos) (by positivity)
    (by positivity) hε hrel hden ?_
  refine (sum_le_sum (fun a ha => SqTrMass_half (r := r) (hbad a ha))).trans ?_
  rw [← mul_sum, ← SqTrFourier_parseval A χ X (fun x hx' y hy' =>
    horth _ (hx hx') _ (hx hy'))]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)


theorem SqTr_law_of_weights {A Good : Finset Ω} (hsub : Good ⊆ A)
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a ∈ A, w a)
    {ε : ℝ} (htail : (1 - ε) * ∑ a ∈ A, w a ≤ ∑ a ∈ Good, w a)
    (χ : Ω → G →+ UnitAddCircle) (B T : Finset G)
    (hnear : ∀ a ∈ Good, ∀ b ∈ B, ‖χ a b‖ ≤ 1 / 1000)
    (hmom : ∀ z ∈ T, ∑ a ∈ A, (w a : ℂ) * SqTrExp (χ a z) = 0) :
    ∃ (P : SqTrLaw) (ψ : P.ι → G →+ UnitAddCircle),
      1 - ε ≤ P.prob P.good ∧
      (∀ a ∈ P.good, ∀ b ∈ B, ‖ψ a b‖ ≤ 1 / 1000) ∧
      ∀ z ∈ T, P.moment (fun a => ψ a z) = 0 := by
  let s := ∑ a ∈ A, w a
  let P : SqTrLaw := ⟨Ω, A, Good, fun a => w a / s, hsub, fun a =>
    div_nonneg (hw a) hpos.le, by rw [← sum_div]; exact div_self hpos.ne'⟩
  refine ⟨P, χ, ?_, hnear, ?_⟩
  · change 1 - ε ≤ ∑ a ∈ Good, w a / s
    rw [← sum_div, le_div_iff₀ hpos]
    exact htail
  · intro z hz
    change ∑ a ∈ A, (↑(w a / s) : ℂ) * SqTrExp (χ a z) = 0
    simp_rw [Complex.ofReal_div, div_mul_eq_mul_div, ← sum_div, hmom z hz, zero_div]

end



section
open Finset
open scoped ComplexConjugate

variable {α : Type}

noncomputable def sqMTest (S : Finset α) (f : α → UnitAddCircle) :=
  ∑ i ∈ S, SqTrExp (f i)

lemma sqMTestSquare (S : Finset α) (f : α → UnitAddCircle) :
    ((‖sqMTest S f‖^2:ℝ):ℂ) =
    ∑ i ∈ S, ∑ j ∈ S, SqTrExp (f i - f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, sqMTest, map_sum, sum_mul_sum]
  simp only [sub_eq_add_neg, SqTrExp_add, SqTrExp_neg]

lemma sqMTestStrong (S : Finset α) (f : α → UnitAddCircle)
    (h : ∀ i ∈ S, ‖f i‖ ≤ 1/16) :
    (S.card:ℝ)/2 ≤ ‖sqMTest S f‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [sqMTest, Complex.re_sum]
  calc
    _ = ∑ _i ∈ S, (1/2:ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun i hi => by
      have hh := Complex.re_le_norm (1-SqTrExp (f i))
      rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at hh
      linarith only [hh,SqTr_chord_upper (f i),h i hi]

lemma sqMLawTest (P : SqTrLaw) (S : Finset α) (f : P.ι → α → UnitAddCircle) :
    ((∑ x ∈ P.samples, P.w x * ‖sqMTest S (f x)‖^2:ℝ):ℂ) =
    ∑ i ∈ S, ∑ j ∈ S, P.moment (fun x => f x i - f x j) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul, sqMTestSquare, mul_sum, SqTrLaw.moment]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma sqMLawParseval (P : SqTrLaw) (S : Finset α) (f : P.ι → α → UnitAddCircle)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.moment (fun x => f x i - f x j) = 0) :
    ∑ x ∈ P.samples, P.w x * ‖sqMTest S (f x)‖^2 = (S.card:ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [sqMLawTest]
  calc
    _ = ∑ _i ∈ S, (1:ℂ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [sum_eq_single_of_mem i hi (fun j hj hji => h i hi j hj hji.symm)]
      simp [SqTrLaw.moment,SqTrExp_zero,← Complex.ofReal_sum, P.total]
    _ = _ := by simp

lemma sqMLawClose (P : SqTrLaw) (S : Finset α) (f : P.ι → α → UnitAddCircle)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.moment (fun x => f x i - f x j) = 0)
    (hS : 0 < S.card) {T : Finset P.ι} (hT : T ⊆ P.samples)
    (hf : ∀ x ∈ T, ∀ i ∈ S, ‖f x i‖ ≤ 1/16) :
    P.prob T * (S.card:ℝ) ≤ 4 := by
  have hh : P.prob T * ((S.card:ℝ)/2)^2 ≤ (S.card:ℝ) := by
    conv_rhs => rw [← sqMLawParseval P S f h]
    rw [SqTrLaw.prob,sum_mul]
    refine le_trans (sum_le_sum (s:=T) (g:=fun x => P.w x * ‖sqMTest S (f x)‖^2) ?_)
      (sum_le_sum_of_subset_of_nonneg hT fun x _ _ => mul_nonneg (P.nonneg _) (sq_nonneg _))
    exact fun x hx => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (sqMTestStrong S _ (hf x hx)) _) (P.nonneg _)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<S.card by positivity)
  linarith only [hh]
end



section
open Finset

def sqMFlat (P : SqTrLaw) (g : P.ι → UnitAddCircle) (K : ℕ) : Prop :=
  ∀ j : ℤ, j ≠ 0 → |j| ≤ (K:ℤ) → P.moment (fun x => j • g x) = 0

lemma sqMMomentConst (P : SqTrLaw) (g : P.ι → UnitAddCircle) (c : UnitAddCircle) :
    P.moment (fun a => g a + c) = P.moment g * SqTrExp c := by
  simp only [SqTrLaw.moment,SqTrExp_add,mul_assoc,sum_mul]

lemma sqMFlatTranslate {P : SqTrLaw} {g : P.ι → UnitAddCircle} {K : ℕ}
    (h : sqMFlat P g K) (c : UnitAddCircle)
    {i j : ℕ} (hi : i < K) (hj : j < K) (hne : i ≠ j) :
    P.moment (fun x => i • (g x - c) - j • (g x - c)) = 0 := by
  have he : (fun x => i • (g x - c) - j • (g x - c)) =
      (fun x => ((i:ℤ)-j) • g x + -(((i:ℤ)-j) • c)) := by
    funext x
    simp only [smul_sub,sub_smul,Nat.cast_smul_eq_nsmul]
    abel
  rw [he,sqMMomentConst,h _ (by omega) (by rw [abs_le]; omega),zero_mul]

lemma sqMArcBound {P : SqTrLaw} {g : P.ι → UnitAddCircle} {K M : ℕ}
    (h : sqMFlat P g K) (c : UnitAddCircle)
    (hK : M ≤ K) {T : Finset P.ι} (hT : T ⊆ P.samples)
    (hne : ∀ x ∈ T, ((M-1:ℕ):ℝ) * ‖g x - c‖ ≤ 1/16) :
    P.prob T * (M:ℝ) ≤ 4 := by
  by_cases hm : M=0
  · simp [hm]
  have hcard : 0 < (range M).card := by rw [card_range]; omega
  rw [← card_range M]
  refine sqMLawClose P (range M) (fun x i => i • (g x - c)) ?_ hcard hT ?_
  · intro i hi j hj
    exact sqMFlatTranslate h c ((mem_range.mp hi).trans_le hK) ((mem_range.mp hj).trans_le hK)
  · intro x hx i hi
    refine norm_nsmul_le.trans (le_trans ?_ (hne x hx))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ M-1 by have := mem_range.mp hi; omega)) (norm_nonneg _)

lemma sqMUnionMass {P : SqTrLaw} {α : Type} (A : Finset α) (T : α → Finset P.ι)
    (h : ∀ x ∈ P.good, ∃ a ∈ A, x ∈ T a) {M : ℕ}
    (hc : ∀ a ∈ A, P.prob (T a) * (M:ℝ) ≤ 4) (hg : 1/2 ≤ P.prob P.good) :
    M ≤ 8*A.card := by
  classical
  have h1 : P.prob P.good ≤ ∑ a ∈ A, P.prob (T a) := by
    refine le_trans (P.prob_le (show P.good ⊆ A.biUnion T from
      fun x hx => mem_biUnion.mpr (h x hx))) ?_
    clear h hc
    induction A using Finset.induction_on with
    | empty => simp [SqTrLaw.prob]
    | insert a A ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have he := sum_union_inter (s₁:=T a) (s₂:=A.biUnion T) (f:=P.w)
      have hn := P.prob_nonneg (T a ∩ A.biUnion T)
      unfold SqTrLaw.prob at *
      linarith only [he, hn, ih]
  have h2 : (1/2:ℝ)*M ≤ A.card * (4:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (hg.trans h1) (by positivity : 0 ≤ (M:ℝ))).trans ?_
    rw [sum_mul]
    simpa using sum_le_sum hc
  have h3 : (M:ℝ) ≤ 8*A.card := by linarith
  exact_mod_cast h3

end



section
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def sqMNear (s : G) (W : ℕ) (x y : G) : Prop :=
  ∃ k : ℤ, |k| ≤ 2*(W:ℤ) ∧ x-y = k • s

lemma sqMNearRefl (s : G) (W : ℕ) (x : G) : sqMNear s W x x :=
  ⟨0, by simp, by simp⟩

lemma sqMNearSymm {s x y : G} {W : ℕ} (h : sqMNear s W x y) : sqMNear s W y x := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨-k,by rwa [abs_neg], by rw [neg_smul, ← h, neg_sub]⟩

lemma sqMPack (s : G) (W : ℕ) (S : Finset G) :
    ∃ A ⊆ S, sqMSeparated s W A ∧ ∀ x ∈ S, ∃ a ∈ A, sqMNear s W x a := by
  let T := S.powerset.filter (sqMSeparated s W)
  have hn : T.Nonempty := ⟨∅,by simp [T,sqMSeparated]⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image T Finset.card hn
  obtain ⟨has, hs⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp has,hs,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ A := fun hxa => h x hxa (sqMNearRefl _ _ _)
  have hi : insert x A ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp has)),?_⟩
    intro y hy' z hz' k hk he
    rcases mem_insert.mp hy' with rfl|hy <;> rcases mem_insert.mp hz' with rfl|hz
    · rfl
    · exact (h z hz ⟨k,hk,he⟩).elim
    · exact (h y hy (sqMNearSymm ⟨k,hk,he⟩)).elim
    · exact hs y hy z hz k hk he
  have hc := hmax _ hi
  rw [card_insert_of_notMem hn] at hc
  omega

def sqMGradeClose (P : SqTrLaw) (g : P.ι → UnitAddCircle) (b : P.ι → G)
    (s : G) (W M : ℕ) : Prop :=
  ∀ x ∈ P.good, ∀ y ∈ P.good, sqMNear s W (b x) (b y) →
    ((M-1:ℕ):ℝ) * ‖g x - g y‖ ≤ 1/16

lemma sqMSpread {P : SqTrLaw} {g : P.ι → UnitAddCircle} {b : P.ι → G}
    {s : G} {W M K : ℕ}
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g K) (hK : M ≤ K)
    (hne : sqMGradeClose P g b s W M) :
    ∃ A ⊆ P.good.image b, sqMSeparated s W A ∧ M ≤ 8*A.card := by
  obtain ⟨A,hA,hs,hcover⟩ := sqMPack s W (P.good.image b)
  refine ⟨A,hA,hs,?_⟩
  let T := fun a => P.good.filter fun x => sqMNear s W (b x) a
  refine sqMUnionMass A T ?_ ?_ hg
  · intro x hx
    obtain ⟨a,ha,hh⟩ := hcover _ (mem_image_of_mem b hx)
    exact ⟨a,ha,mem_filter.mpr ⟨hx,hh⟩⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hA ha)
    refine sqMArcBound h (g y) hK ((filter_subset _ _).trans P.subset) ?_
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact hne _ hx _ hy hh

end





section
open Finset
open scoped Classical Pointwise

variable {X G : Type} [AddCommGroup X] [AddCommGroup G] [DecidableEq G]
variable {P : SqTrLaw} {g : P.ι → UnitAddCircle}

lemma sqMExcludeLevel {N W R K M k : ℕ} {a : Fin k → G} {s : G} {b : P.ι → G}
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g K) (hK : M ≤ K)
    (hne : sqMGradeClose P g b s W M) (hr : 0 < R) (hrN : R ≤ N)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : sqMSlow ↑(P.good.image b) a s N W R)
    (hsize : 8*(R^3 * ((7^k*7) * (sqMPacket a s N W).card)) < M*(W+1)) :
    False := by
  obtain ⟨A,hA,hsep,hcard⟩ := sqMSpread hg h hK hne
  have hh := sqMPricePacket (a:=a) hr hrN hsep ht hroot (fun y hy => hslow.2 y (hA hy))
  rw [Fintype.card_fin] at hh
  apply hsize.not_ge
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 8 hh

lemma sqMEnoughPhases {N W R J D K M k : ℕ} {a : Fin k → G} {s : G} {b : P.ι → G}
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g K) (hK : M ≤ K)
    (hne : sqMGradeClose P g b s W M)
    (hd : 0 < D) (hj : 0 < J) (hn : N=J*D)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : sqMSlow ↑(P.good.image b) a s N W R)
    (hsize : 8*(R^3 * ((15^k*15) * (sqMPacket a s N W).card)) < J*(M*(W+1))) :
    ∃ p : ℕ, 0 < p ∧ p ≤ sqMDetBound k ((16+2*(R*J))*N) ∧
      sqMPhaseRelation ↑(P.good.image b) s R p
        (sqMError k ((16+2*(R*J))*N) ((16+2*(R*J))*W) N W) := by
  obtain ⟨A,hA,hsep,hcard⟩ := sqMSpread hg h hK hne
  have hh := sqMFinitePhases hd hj hn hr hrN hjN hsep (show (A:Set G) ⊆ ↑(P.good.image b)
    from hA) ht hroot hslow.2
  rw [Fintype.card_fin] at hh
  apply hh
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 8)
  refine hsize.trans_le ?_
  calc
    _ ≤ J*(8*A.card*(W+1)) := by gcongr
    _ = _ := by ring

lemma sqMQuantile {N W R J D K M k : ℕ} {a : Fin k → X →+ UnitAddCircle}
    {L : X →+ ℤ} {b : P.ι → X →+ UnitAddCircle} {u : ℝ}
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g K) (hK : M ≤ K)
    (hL : Function.Surjective L) (hu : 0 < u) (hW : (W:ℝ)*u < 1)
    (hne : sqMGradeClose P g b (sqMLabel L u) W M)
    (hd : 0 < D) (hj : 0 < J) (hn : N=J*D)
    (hr : 0 < R) (hrN : R ≤ N) (hjN : R*J*R ≤ N)
    (hrough : SqTwRough (sqMDetBound k ((16+2*(R*J))*N) * R) (Nat.card L.ker))
    (hslow : sqMSlow ↑(P.good.image b) a (sqMLabel L u) N W R)
    (hsize : 8*(R^3 * ((15^k*15) * (sqMPacket a (sqMLabel L u) N W).card)) < J*(M*(W+1))) :
    ∃ p : ℕ, 0 < p ∧ p ≤ sqMDetBound k ((16+2*(R*J))*N) ∧
      sqMRationalLabel L ↑(P.good.image b) R p
        (sqMError k ((16+2*(R*J))*N) ((16+2*(R*J))*W) N W * u) := by
  have hc : SqTwRough R (Nat.card L.ker) := by
    intro n hn' hnR
    refine hrough _ hn' (hnR.trans (Nat.le_mul_of_pos_left _ ?_))
    unfold sqMDetBound
    exact Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  obtain ⟨p,hp,hpb,hrp⟩ := sqMEnoughPhases hg h hK hne hd hj hn hr hrN hjN
    (sqMScalarInj hL hu hW) (sqMRootsBound hL hc) hslow hsize
  refine ⟨p,hp,hpb,sqMPhaseToLabel hL hu hp ?_ hrp⟩
  exact fun n hn' hh => hrough n hn' (hh.trans (Nat.mul_le_mul_right R hpb))

end



section
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {k : ℕ}
variable {P : SqTrLaw} {g : P.ι → UnitAddCircle}

def sqMGradeRadius (P : SqTrLaw) (g : P.ι → UnitAddCircle) (b : P.ι → G)
    (s : G) (W : ℕ) (D : ℝ) : Prop :=
  ∀ x ∈ P.good, ∀ y ∈ P.good, sqMNear s W (b x) (b y) → D * ‖g x - g y‖ ≤ 1/16

lemma sqMMode {R W N J B K : ℕ} {a : Fin k → G} {s : G} {b : P.ι → G}
    {r : ℝ} {c : ℕ} (hc : c ≤ 15) (hR : 8*(15^B) < R) (hk : k < B)
    (hj : 0 < J) (hr : 0 < r)
    (hjr : (R:ℝ)^4 ≤ (J:ℝ)*r) (hK : r * sqMVol a s N W < (K:ℝ))
    (hne : sqMGradeRadius P g b s W (r * sqMVol a s N W)) :
    ∃ M ≤ K, sqMGradeClose P g b s W M ∧
      8*(R^3 * ((c^k*c) * (sqMPacket a s N W).card)) < J*(M*(W+1)) := by
  have hv : 0 < sqMVol a s N W :=
    div_pos (by exact_mod_cast card_pos.mpr ⟨_,sqMPacketZero _ _ _ _⟩) (by positivity)
  obtain ⟨M,hle,hlo,hhi⟩ := sqMChooseMode hv.le hr hK
  refine ⟨M,hle,?_,?_⟩
  · intro x hx y hy hh
    exact (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans (hne _ hx _ hy hh)
  · have hh : ((↑(8*(R^3*(c^k*c)):ℕ)):ℝ) * sqMVol a s N W < ((J*M:ℕ):ℝ) := by
      refine (sqMVolumeSize hR hk hv hc).trans ?_
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hjr hv.le) ?_
      rw [mul_assoc, Nat.cast_mul]
      exact mul_lt_mul_of_pos_left hhi (by positivity)
    simpa only [mul_assoc] using sqMVolNat hh

lemma sqMHeavyContradiction {R W N B K : ℕ} {a : Fin k → G} {s : G} {b : P.ι → G}
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g K)
    (hR : 8*(15^B) < R) (hk : k < B) (hrN : R ≤ N)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G)
    (hslow : sqMSlow ↑(P.good.image b) a s N W R)
    (hK : (R:ℝ)^4 * sqMVol a s N W < (K:ℝ))
    (hne : sqMGradeRadius P g b s W ((R:ℝ)^4 * sqMVol a s N W)) : False := by
  have hr : 0 < R := by omega
  obtain ⟨M,hle,hc,hs⟩ := sqMMode (c:=7) (J:=1) (by decide) hR hk (by decide)
    (by positivity) (by simp) hK hne
  rw [one_mul] at hs
  exact sqMExcludeLevel hg h hle hc hr hrN ht hroot hslow hs

end



section
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {R : ℕ}

lemma sqMRealLarge (hr : 8*(15^1100) < R) : 1 < (R:ℝ) := by
  have hh : 0 < (15:ℕ)^1100 := by positivity
  exact_mod_cast (show 1 < R by omega)

set_option maxRecDepth 16384 in
lemma sqMFastMax {s : G} {Ω : Set G} {W : ℕ}
    (hr : 8*(15^1100) < R)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hmax : ∀ k ≤ 1100, ∀ a : Fin k → G, (∀ i, a i ∈ Ω) →
      sqMVol a s (R^380) W ≤ (R:ℝ)^1004) :
    ∃ k < 1100, ∃ a : Fin k → G, sqMSlow Ω a s (R^380) W R ∧
      1 ≤ sqMVol a s (R^380) W ∧ sqMVol a s (R^380) W ≤ (R:ℝ)^1004 := by
  obtain ⟨k,hk,a,hs⟩ := sqMVolGreedy (R:=R) (K:=1100) (N:=R^380) (Ω:=Ω) ht
    (fun a ha => (hmax _ le_rfl _ ha).trans_lt
      (pow_lt_pow_right₀ (sqMRealLarge hr) (by decide)))
  exact ⟨k,hk,a,hs,sqMVolMin _ _ _ _ ht,hmax k hk.le a hs.1⟩

lemma sqMScaleBounds (hr : 1 < (R:ℝ)) :
    0 < R ∧ R ≤ R^380 ∧ R*R^100*R ≤ R^380 ∧ R^380 = R^100*R^280 := by
  have h : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  refine ⟨h,?_,?_,?_⟩
  · exact Nat.le_self_pow (by decide) R
  · have hh : R*R^100*R = R^102 := by rw [←pow_succ',←pow_succ]
    rw [hh]
    exact Nat.pow_le_pow_right h (by decide)
  · exact pow_add _ 100 280

set_option maxRecDepth 16384 in
lemma sqMHeavyMode {V : ℝ} (hr : 1 < (R:ℝ)) (hv : V ≤ (R:ℝ)^904) :
    (R:ℝ)^4 * V < ↑(R^998:ℕ) := by
  rw [Nat.cast_pow]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by positivity)) ?_
  rw [←pow_add]
  exact pow_lt_pow_right₀ hr (by decide)

set_option maxRecDepth 16384 in
lemma sqMLightMode {V : ℝ} (hr : 1 < (R:ℝ)) (hv : V ≤ (R:ℝ)^1004) :
    0 < (1:ℝ)/R^70 ∧ (R:ℝ)^4 ≤ ↑(R^100:ℕ) * ((1:ℝ)/R^70) ∧
    ((1:ℝ)/R^70) * V < ↑(R^998:ℕ) := by
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ hr.le (by decide)
  · rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),←pow_add]
    exact hv.trans_lt (pow_lt_pow_right₀ hr (by decide))

lemma sqMDetBoundMono {k m D : ℕ} (h : k ≤ m) :
    sqMDetBound k D ≤ sqMDetBound m D :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (by omega) h)

def sqMMaxDet (R : ℕ) := sqMDetBound 1100 ((16+2*(R*R^100))*R^380)

def sqMMaxError (R W : ℕ) :=
  sqMError 1100 ((16+2*(R*R^100))*R^380) ((16+2*(R*R^100))*W) (R^380) W

lemma sqMErrorMono {k m D E N W : ℕ} (h : k ≤ m) :
    sqMError k D E N W ≤ sqMError m D E N W := by
  unfold sqMError
  have hd := sqMDetBoundMono (D:=D) h
  gcongr

end



section
open Finset
open scoped Classical Pointwise

variable {G X : Type} [AddCommGroup G] [AddCommGroup X] [DecidableEq G]
variable {P : SqTrLaw} {g : P.ι → UnitAddCircle}

def sqMMax (P : SqTrLaw) (b : P.ι → G) (s : G) (W R : ℕ) (D : ℝ) : Prop :=
  ∀ k ≤ 1100, ∀ a : Fin k → G, (∀ i, a i ∈ P.good.image b) →
    sqMVol a s (R^380) W ≤ D

def sqMStop (P : SqTrLaw) (b : P.ι → G) (s : G) (W R : ℕ) (V : ℝ) : Prop :=
  1 ≤ V ∧ V ≤ (R:ℝ)^1004 ∧ ∃ k < 1100, ∃ a : Fin k → G,
   sqMSlow ↑(P.good.image b) a s (R^380) W R ∧ V = sqMVol a s (R^380) W

lemma sqMExistStop {R W : ℕ} {s : G} {b : P.ι → G} (hr : 8*(15^1100) < R)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hmax : sqMMax P b s W R ((R:ℝ)^1004)) :
    ∃ V, sqMStop P b s W R V := by
  obtain ⟨k,hk,a,hs,hl,hu⟩ := sqMFastMax (Ω:=(P.good.image b : Set G)) hr ht (fun k hk a ha => hmax k hk a ha)
  exact ⟨_,hl,hu,k,hk,a,hs,rfl⟩

lemma sqMStopHeavy {R W : ℕ} {s : G} {b : P.ι → G} {V : ℝ}
    (hr : 8*(15^1100) < R) (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g (R^998))
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hroot : sqMRootBound R G) (hmax : sqMMax P b s W R ((R:ℝ)^904))
    (hs : sqMStop P b s W R V)
    (hne : sqMGradeRadius P g b s W ((R:ℝ)^4*V)) : False := by
  obtain ⟨_,_,k,hk,a,hslow,rfl⟩ := hs
  have hr' := sqMRealLarge hr
  exact sqMHeavyContradiction hg h hr hk (sqMScaleBounds hr').2.1 ht hroot hslow
    (sqMHeavyMode hr' (hmax k hk.le a hslow.1)) hne

lemma sqMRationalLabelMono {L : X →+ ℤ} {Ω : Set (X →+ UnitAddCircle)}
    {R p : ℕ} {E F : ℝ} (h : sqMRationalLabel L Ω R p E) (he : E ≤ F) :
    sqMRationalLabel L Ω R p F := by
  intro b hb
  obtain ⟨n,z,e,hn,hle,hz,he',hh⟩ := h _ hb
  exact ⟨n,z,e,hn,hle,hz,he'.trans he,hh⟩

def sqMResult (P : SqTrLaw) (b : P.ι → X →+ UnitAddCircle) (L : X →+ ℤ)
    (R W : ℕ) (u : ℝ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p ≤ sqMMaxDet R ∧
    sqMRationalLabel L ↑(P.good.image b) R p (sqMMaxError R W * u)

set_option maxRecDepth 4096 in
lemma sqMStopLight {R W : ℕ} {b : P.ι → X →+ UnitAddCircle} {V u : ℝ}
    {L : X →+ ℤ} (hr : 8*(15^1100) < R) (hg : 1/2 ≤ P.prob P.good)
    (h : sqMFlat P g (R^998)) (hL : Function.Surjective L)
    (hu : 0 < u) (hW : (W:ℝ)*u < 1)
    (hrough : SqTwRough (sqMMaxDet R * R) (Nat.card L.ker))
    (hs : sqMStop P b (sqMLabel L u) W R V)
    (hne : sqMGradeRadius P g b (sqMLabel L u) W ((1/(R:ℝ)^70)*V)) :
    sqMResult P b L R W u := by
  obtain ⟨_,hV,k,hk,a,hslow,rfl⟩ := hs
  have hr' := sqMRealLarge hr
  obtain ⟨hpos,hrN,hjN,hn⟩ := sqMScaleBounds hr'
  obtain ⟨ha,hb,hc⟩ := sqMLightMode hr' hV
  obtain ⟨m,hm,hc',hsize⟩ := sqMMode (c:=15) le_rfl hr hk (by positivity) ha hb hc hne
  obtain ⟨p,hp,hb,hp'⟩ := sqMQuantile hg h hm hL hu hW hc'
    (by positivity) (by positivity) hn hpos hrN hjN
    (fun n hn hh => hrough n hn (hh.trans (Nat.mul_le_mul_right _ (sqMDetBoundMono hk.le))))
    hslow hsize
  refine ⟨p,hp,hb.trans (sqMDetBoundMono hk.le),sqMRationalLabelMono hp' ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sqMErrorMono hk.le) hu.le

end



section

set_option maxRecDepth 4096 in
lemma sqMSmallDrop (v : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : v 0 ≤ r^300 * v 300) :
    ∃ j < 300, v j ≤ r * v (j+1) := by
  by_contra! hbad
  have hh : ∀ j, 0 < j → j ≤ 300 → r^j * v j < v 0 := by
    intro j hj hle
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k=0
      · subst k
        simpa using hbad 0 (by decide)
      · rw [pow_succ, mul_assoc]
        exact (mul_lt_mul_of_pos_left (hbad k hle) (by positivity)).trans (ih (by omega) (by omega))
  exact h.not_gt (hh _ (by decide) le_rfl)

lemma sqMFirstLevel {L u z : ℕ} {F : ℕ → ℕ} (h0 : F 0 ≤ u)
    (hstep : ∀ i < L, F (i+1) ≤ F i + u) (h : z ≤ F L) :
    ∃ i ≤ L, z ≤ F i ∧ F i ≤ z+u := by
  classical
  have he : ∃ i, z ≤ F i := ⟨L,h⟩
  let i := Nat.find he
  refine ⟨i, Nat.find_min' he h, Nat.find_spec he, ?_⟩
  have hi : i ≤ L := Nat.find_min' he h
  by_cases hz : i=0
  · rw [hz]; omega
  have hp : F (i-1) < z := lt_of_not_ge (Nat.find_min he (show i-1 < i by omega))
  have hh := hstep (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  omega

lemma sqMSelectLevels {L u : ℕ} {F : ℕ → ℕ} {R : ℝ} (hr : 1 ≤ R)
    (hu : 0 < u) (h0 : F 0 ≤ u) (hm : Monotone F)
    (hstep : ∀ i < L, F (i+1) ≤ F i + u) (h : 1000*u ≤ F L)
    (v : ℕ → ℝ)
    (hv : ∀ i ≤ L, 200*u ≤ F i → F i ≤ 801*u → 1 ≤ v i ∧ v i ≤ R^1004) :
    ∃ i j : ℕ, i < j ∧ j ≤ L ∧ 200*u ≤ F i ∧ F i+u ≤ F j ∧
      F j ≤ 801*u ∧ v i ≤ R^5 * v j := by
  have hs : ∀ k ≤ 300, ∃ i ≤ L, (200+2*k)*u ≤ F i ∧ F i ≤ (200+2*k)*u+u := by
    intro k hk
    exact sqMFirstLevel h0 hstep ((Nat.mul_le_mul_right u (show 200+2*k ≤ 1000 by omega)).trans h)
  choose! i hi hl hu' using hs
  have hb : ∀ k ≤ 300, 200*u ≤ F (i k) ∧ F (i k) ≤ 801*u := by
    intro k hk
    refine ⟨(Nat.mul_le_mul_right u (by omega : 200 ≤ 200+2*k)).trans (hl k hk), ?_⟩
    refine (hu' k hk).trans ?_
    have := Nat.mul_le_mul_right u (by omega : 200+2*k ≤ 800)
    omega
  have hvol : v (i 0) ≤ (R^5)^300 * v (i 300) := by
    have h1 := (hv _ (hi 0 (by decide)) (hb 0 (by decide)).1 (hb 0 (by decide)).2).2
    have h2 := (hv _ (hi 300 le_rfl) (hb 300 le_rfl).1 (hb 300 le_rfl).2).1
    rw [← pow_mul]
    exact h1.trans ((pow_le_pow_right₀ hr (show 1004 ≤ 5*300 by decide)).trans
      (le_mul_of_one_le_right (by positivity) h2))
  obtain ⟨k,hk,hv'⟩ := sqMSmallDrop (fun k => v (i k)) (R^5) (by positivity) hvol
  have hgap : F (i k) + u ≤ F (i (k+1)) := by
    refine le_trans ?_ (hl (k+1) hk)
    have he : (200+2*(k+1))*u = (200+2*k)*u + u + u := by ring
    rw [he]
    exact Nat.add_le_add_right (hu' k hk.le) u
  have hi' : i k < i (k+1) := lt_of_not_ge fun hh => by
    have := hm hh
    omega
  exact ⟨_,_,hi',hi (k+1) hk,(hb _ hk.le).1,hgap,(hb _ hk).2,hv'⟩

end



section
open Finset
open scoped Classical Pointwise

def sqMHeavy (F : ℕ → ℕ) (u i : ℕ) : Prop :=
  (if i=0 then 0 else F (i-1)) + u < F i

lemma sqMHeavyLower {F : ℕ → ℕ} {u i : ℕ} (h : sqMHeavy F u i) :
    u ≤ F i := by
  unfold sqMHeavy at h
  omega

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
variable {P : SqTrLaw} {g : P.ι → UnitAddCircle}

lemma sqMSelection {R K u : ℕ} {F : ℕ → ℕ}
    (b : ∀ i, P.ι → X i →+ UnitAddCircle) (L : ∀ i, X i →+ ℤ)
    (w : ℕ → ℕ) (e : ℕ → ℝ)
    (hr : 8*(15^1100) < R) (hu : 0 < u) (hm : Monotone F) (htot : 1000*u ≤ F K)
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g (R^998))
    (hL : ∀ i ≤ K, Function.Surjective (L i))
    (he : ∀ i ≤ K, 0 < e i) (hw : ∀ i ≤ K, (w i:ℝ)*e i < 1)
    (hrough : ∀ i ≤ K, SqTwRough (sqMMaxDet R * R) (Nat.card (L i).ker))
    (hmax : ∀ i ≤ K, u ≤ F i → sqMMax P (b i) (sqMLabel (L i) (e i)) (w i) R ((R:ℝ)^1004))
    (hbig : ∀ i ≤ K, sqMHeavy F u i →
      sqMMax P (b i) (sqMLabel (L i) (e i)) (w i) R ((R:ℝ)^904))
    (hclose : ∀ i ≤ K, sqMHeavy F u i →
      ∀ V, sqMStop P (b i) (sqMLabel (L i) (e i)) (w i) R V →
      sqMGradeRadius P g (b i) (sqMLabel (L i) (e i)) (w i) ((R:ℝ)^4*V))
    (hpair : ∀ i j : ℕ, i < j → j ≤ K → 200*u ≤ F i → F i+u ≤ F j → F j ≤ 801*u →
      ∀ V V', sqMStop P (b i) (sqMLabel (L i) (e i)) (w i) R V →
      sqMStop P (b j) (sqMLabel (L j) (e j)) (w j) R V' →
      V ≤ (R:ℝ)^5*V' →
      sqMGradeRadius P g (b i) (sqMLabel (L i) (e i)) (w i) ((1/(R:ℝ)^70)*V)) :
    ∃ i ≤ K, 200*u ≤ F i ∧ F i ≤ 801*u ∧ sqMResult P (b i) (L i) R (w i) (e i) := by
  have hex : ∀ i ≤ K, u ≤ F i →
      ∃ V, sqMStop P (b i) (sqMLabel (L i) (e i)) (w i) R V := by
    intro i hi hf
    exact sqMExistStop hr (sqMScalarInj (hL i hi) (he i hi) (hw i hi)) (hmax i hi hf)
  choose! v hv using hex
  have hlight : ∀ i ≤ K, ¬ sqMHeavy F u i := by
    intro i hi hb
    have hc : SqTwRough R (Nat.card (L i).ker) := by
      intro n hn hle
      refine hrough i hi n hn (hle.trans (Nat.le_mul_of_pos_left _ ?_))
      unfold sqMMaxDet sqMDetBound
      exact Nat.mul_pos (Nat.factorial_pos _) (by positivity)
    have hs := hv i hi (sqMHeavyLower hb)
    exact sqMStopHeavy hr hg h (sqMScalarInj (hL i hi) (he i hi) (hw i hi))
      (sqMRootsBound (hL i hi) hc) (hbig i hi hb) hs (hclose i hi hb _ hs)
  have h0 : F 0 ≤ u := by simpa [sqMHeavy] using hlight 0 (Nat.zero_le K)
  have hstep : ∀ i < K, F (i+1) ≤ F i + u := by
    intro i hi
    simpa [sqMHeavy] using hlight (i+1) hi
  obtain ⟨i,j,hij,hj,h1,h2,h3,h4⟩ :=
    sqMSelectLevels (sqMRealLarge hr).le hu h0 hm hstep htot v (by
      intro i hi hf _
      have hh := hv i hi (by omega)
      exact ⟨hh.1,hh.2.1⟩)
  have hi := hij.le.trans hj
  have hs := hv i hi (by omega)
  refine ⟨i,hi,h1,by omega,sqMStopLight hr hg h (hL i hi) (he i hi) (hw i hi)
    (hrough i hi) hs ?_⟩
  exact hpair i j hij hj h1 h2 h3 _ _ hs (hv j hj (by omega)) h4
end




section
open Finset
open scoped Classical BigOperators

variable {Ω I D : Type} [Fintype I] [Fintype D] [Fintype Ω] {K R n u i j k : ℕ}
    {v : Ω → D → ℤ} {l : Ω → ℕ} {B δ : ℝ} {x : I → Ω} {T : Finset I}

def sqMLayerEvent (l : Ω → ℕ) (i j : ℕ) (f : Fin k → Ω → UnitAddCircle)
    (ε : ℝ) (w : Ω) : Prop :=
  (i ≤ l w ∧ l w ≤ j) ∧ ∀ t, ‖f t w‖ ≤ ε

structure sqMObserved (v : Ω → D → ℤ) (l : Ω → ℕ) (x : I → Ω) (T : Finset I)
    (K R n u : ℕ) (B δ : ℝ) : Prop where
  regular : sqMUniform v (sqMLayerMask l (K:=K)) 1101 n (1/(R:ℝ)^1002) δ x
  budget : 1101*B ≤ (n:ℝ)*δ
  width : 0 < δ
  nonneg : 0 ≤ B
  count : n+n ≤ u

def sqMObservedPhase (v : Ω → D → ℤ) (x : I → Ω) (S : Finset I)
    (B : ℝ) (g : Ω → UnitAddCircle) : Prop :=
  sqMLinear v g ∧ ∑ t ∈ S, ‖g (x t)‖ ≤ B

lemma sqMObservedSub {g : Ω → UnitAddCircle} {S : Finset I} (hs : S ⊆ T)
    (h : sqMObservedPhase v x T B g) : sqMObservedPhase v x S B g :=
  ⟨h.1,(sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => norm_nonneg _)).trans h.2⟩

lemma sqMObservedCluster (h : sqMObserved v l x T K R n u B δ)
    {f : Fin k → Ω → UnitAddCircle} (hi : i ≤ K) (hj : j ≤ K)
    (he : u ≤ (sqMIndex T (l ∘ x) i j).card) (hk : k ≤ 1100)
    (hf : ∀ t, sqMObservedPhase v x T B (f t)) :
    1/(R:ℝ)^1002 ≤ SqPrProb (sqMLayerEvent l i j f (2*δ)) := by
  let z : Fin (K+1) × Fin (K+1) := (⟨i,by omega⟩,⟨j,by omega⟩)
  have hc := h.count
  have hh : n ≤ (sqMIndex T (l ∘ x) i j).card := by omega
  exact sqMUniformSum (f:=f) h.regular z (by omega) (fun t => (hf t).1) h.width hh
    (sqMIndexPass hi hj) (sqMIndexBudget hc he h.width h.nonneg (by omega) h.budget)
    (fun t => (sqMObservedSub (sqMIndexSub _ _ _ _) (hf t)).2)

lemma sqMObservedAux (h : sqMObserved v l x T K R n u B δ)
    {f : Fin k → Ω → UnitAddCircle} {g : Ω → UnitAddCircle} (hi : i ≤ K) (hj : j ≤ K)
    (he : u ≤ (sqMIndex T (l ∘ x) i j).card) (hk : k ≤ 1100)
    (hf : ∀ t, sqMObservedPhase v x T B (f t))
    (hg : sqMObservedPhase v x (sqMIndex T (l ∘ x) i j) B g) :
    1/(R:ℝ)^1002 ≤ SqPrProb (fun w => sqMLayerEvent l i j f (2*δ) w ∧ ‖g w‖ ≤ 2*δ) := by
  let z : Fin (K+1) × Fin (K+1) := (⟨i,by omega⟩,⟨j,by omega⟩)
  have hc := h.count
  have hh : n ≤ (sqMIndex T (l ∘ x) i j).card := by omega
  have hB := sqMIndexBudget (k:=k+1) hc he h.width h.nonneg (by omega) h.budget
  rw [Nat.cast_add,Nat.cast_one] at hB
  refine le_trans (sqMUniformAux (f:=f) h.regular z (by omega) (fun t => (hf t).1)
    hg.1 h.width hh (sqMIndexPass hi hj) hB
    (fun t => (sqMObservedSub (sqMIndexSub _ _ _ _) (hf t)).2) hg.2) (SqPrProb_mono ?_)
  exact fun w hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩

end
