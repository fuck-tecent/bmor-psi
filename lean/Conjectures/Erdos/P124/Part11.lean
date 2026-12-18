import Conjectures.Erdos.P124.Part10
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section
open Finset Matrix

section ERMixed
variable {ι κ I J : Type} [Fintype ι] [Fintype κ] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J] {r : ℕ}

lemma erSelect {w d e : ι → ℕ} {a : ι} {M N : ℕ}
    (hM : 0 < M) (hr : 0 < r) (hre : r ≤ e a + 1)
    (hd : ∀ i, 0 < d i → 4*M*r*w i ≤ N)
    (he : ∀ i, i ≠ a → e i = 0) (hn : w a * e a = N)
    {α β u v : Fin r → ι → ℕ}
    (ha : ∀ i, erSize (α i) < r) (had : ∀ i, α i ≤ d)
    (hb : ∀ i, erSize (β i) < r) (hbe : ∀ i, β i ≤ e) (hbi : Function.Injective β)
    (hu : 64*M*M*(∑ i, erWt w (u i)) < r*N)
    (hv : 64*M*M*(∑ i, erWt w (v i)) < r*N)
    (σ : Equiv.Perm (Fin r)) :
    ∃ i, M * erWt w ((α+u) (σ i) + (β+v) i) < N := by
  let b : Fin r → Fin r := fun i => ⟨β i a,(erSize_at _ _).trans_lt (hb i)⟩
  have hb0 (i j) (hj : j ≠ a) : β i j = 0 :=
    Nat.eq_zero_of_le_zero ((hbe i j).trans (he j hj).le)
  have hbinj : Function.Injective b := by
    intro i j h
    apply hbi
    funext l
    by_cases hl : l = a
    · subst l; exact congrArg Fin.val h
    · rw [hb0 _ _ hl,hb0 _ _ hl]
  obtain ⟨i,hi,huv⟩ := erAverage hM hr b hbinj (fun i => erWt w (u (σ i)))
    (fun i => erWt w (v i)) (by rw [Equiv.sum_comp σ (fun j => erWt w (u j))]; exact hu) hv
  have hwa := erWt_upper hr (had (σ i)) (ha (σ i)).le hd
  have hwb : 4*M*erWt w (β i) ≤ N := by
    rw [erWt,Finset.sum_eq_single a]
    · have hle : 4*M*β i a ≤ e a := by
        change 8*M*β i a < r at hi
        nlinarith only [hi,hre]
      rw [← hn,mul_left_comm]
      exact Nat.mul_le_mul_left _ hle
    · intro l _ hl
      rw [hb0 _ _ hl,mul_zero]
    · simp
  refine ⟨i,?_⟩
  rw [Pi.add_apply,Pi.add_apply,erWt_add,erWt_add,erWt_add]
  nlinarith only [hwa,hwb,huv,Nat.zero_le N]

lemma erParts_rank {i : κ → I} {j : κ → J} {c : κ → ℤ}
    {k : κ → ι → ℕ} {u : I → ι → ℕ} {v : J → ι → ℕ}
    (he : ∀ z, k z = u (i z) + v (j z)) (hx : ∃ y, erVal k c y 0 ≠ 0)
    {s : Fin r → I} {t : Fin r → J}
    (h : erReal (erParts i j c) = (erReal (erParts i j c)).submatrix id t *
      (((erReal (erParts i j c)).submatrix s t)⁻¹ * (erReal (erParts i j c)).submatrix s id)) :
    0 < r := by
  by_contra! hr
  obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
  have hz : erReal (erParts i j c) = 0 := by
    rw [h]
    ext s t
    simp [Matrix.mul_apply]
  obtain ⟨y,hy⟩ := hx
  apply hy
  simp only [erVal,erTerm_zero,he,erMon_add]
  rw [erParts_sum i j c (fun s => erMon y (u s)) (fun t => erMon y (v t)),hz]
  simp

def erSmaller (d w : ι → ℕ) (x : ι → ℝ) (N H M R : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ R →
    erSmall (r • d) w x (r*N) (r*(H+erSize d+r)) (64*M*M)

lemma erMixed {a : ι} {d e w : ι → ℕ} {L M N : ℕ} {x : ι → ℝ}
    (hM : 0 < M) (hd : ∀ r ≤ e a+1, ∀ i, 0 < d i → 4*M*r*w i ≤ N)
    (he : ∀ i, i ≠ a → e i = 0) (hn : w a * e a = N) (ha : d a = 0)
    (hs : erSmaller d w x N L M (e a+1)) (ht : erSmaller e w x N L M (e a+1))
    {i : κ → I} {j : κ → J} (hj : Fintype.card J ≤ e a+1)
    {u : I → ι → ℕ} {v : J → ι → ℕ}
    (hu : Function.Injective u) (hud : ∀ z, u z ≤ d)
    (hv : Function.Injective v) (hve : ∀ z, v z ≤ e)
    {k : κ → ι → ℕ} {c : κ → ℤ} (hk : ∀ z, k z = u (i z) + v (j z))
    (hL : erNorm c ≤ 2^L) (hx : ∃ y, erVal k c y 0 ≠ 0) :
    ∃ p, M * erWt w p < N ∧ erVal k c x p ≠ 0 := by
  let P := erParts i j c
  obtain ⟨r,s,t,hr,hst,hP⟩ := erMinor (erReal P)
  have hr' := erParts_rank hk hx hP
  have hr'' := hr.trans hj
  let A := fun l z => P z (t l)
  let B := fun l z => P (s l) z
  have hA : ((erRaw A).submatrix s id).det ≠ 0 := hst
  have hB : ((erRaw B).submatrix t id).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact hst
  obtain ⟨α,p,hα,hαd,_,hp,hαp,hAp⟩ := erRaise (hs r hr' hr'') hu hud
    (A:=A) (fun l => (erParts_norm_col i j c _).trans hL) ⟨s,hA⟩
  obtain ⟨β,q,hβ,hβe,hβi,hq,hβq,hBq⟩ := erRaise (ht r hr' hr'') hv hve
    (A:=B) (fun l => (erParts_norm_row i j c _).trans hL) ⟨t,hB⟩
  have hPQ : (Matrix.of fun l m => erVal k c x ((α+p) l + (β+q) m)).det ≠ 0 := by
    rw [erParts_mixed c x hk]
    · exact erParts_det hst hP hAp hBq
    · intro l m z g
      by_cases hg : g = a
      · subst g
        exact Or.inl ⟨Nat.eq_zero_of_le_zero ((hud _ _).trans ha.le),
          Nat.eq_zero_of_le_zero ((hαp _ _).trans ha.le)⟩
      · exact Or.inr ⟨Nat.eq_zero_of_le_zero ((hve _ _).trans (he g hg).le),
          Nat.eq_zero_of_le_zero ((hβq _ _).trans (he g hg).le)⟩
  obtain ⟨σ,hσ⟩ := erDetPerm hPQ
  obtain ⟨l,hl⟩ := erSelect hM hr' hr'' (hd _ hr'') he hn hα hαd hβ hβe hβi hp hq σ
  exact ⟨_,hl,hσ l⟩

end ERMixed
end

section
open Finset

section ERSplit
variable {ι : Type} [Fintype ι]

abbrev erBox (d : ι → ℕ) := (i : ι) → Fin (d i+1)

def erDigits {d : ι → ℕ} (u : erBox d) (i : ι) := (u i).val

lemma erDigits_inj (d : ι → ℕ) : Function.Injective (@erDigits ι d) := by
  intro u v e
  funext i
  exact Fin.ext (congrFun e i)

lemma erDigits_le {d : ι → ℕ} (u : erBox d) : erDigits u ≤ d :=
  fun i => Nat.le_of_lt_succ (u i).isLt

def erTail [DecidableEq ι] (a : ι) (d : ι → ℕ) : ι → ℕ :=
  fun i => if i = a then 0 else d i

def erHead [DecidableEq ι] (a : ι) (d : ι → ℕ) : ι → ℕ :=
  fun i => if i = a then d a else 0

lemma erSmall_split [DecidableEq ι] {a : ι} {d w : ι → ℕ}
    {L M N : ℕ} {x : ι → ℝ} (hM : 0 < M)
    (hd : ∀ r ≤ d a+1, ∀ i, i ≠ a → 0 < d i → 4*M*r*w i ≤ N)
    (hn : w a * d a = N)
    (hs : erSmaller (erTail a d) w x N L M (d a+1))
    (ht : erSmaller (erHead a d) w x N L M (d a+1)) :
    erSmall d w x N L M := by
  intro κ _ k c hk hL hx
  let i : κ → erBox (erTail a d) := fun z l =>
    ⟨erTail a (k z) l,by
      simp only [erTail]
      split
      · omega
      · exact Nat.lt_succ_of_le (hk z l)⟩
  let j : κ → Fin (d a+1) := fun z => ⟨k z a,Nat.lt_succ_of_le (hk z a)⟩
  let v : Fin (d a+1) → ι → ℕ := fun t l => if l = a then t.val else 0
  have he : erHead a d a = d a := by simp [erHead]
  refine erMixed (a:=a) (d:=erTail a d) (e:=erHead a d) (i:=i) (j:=j) (v:=v) hM ?_ ?_
    (by rw [he]; exact hn) (by simp [erTail]) (by rw [he]; exact hs)
    (by rw [he]; exact ht) (by simp [he]) (erDigits_inj _) erDigits_le ?_ ?_ ?_ hL hx
  · rw [he]
    intro r hr l hl
    by_cases h : l = a
    · simp [erTail,h] at hl
    · exact hd r hr l h (by simpa [erTail,h] using hl)
  · intro l hl; simp [erHead,hl]
  · intro s t e
    exact Fin.ext (by simpa [v] using congrFun e a)
  · intro t l
    by_cases h : l = a
    · simpa [v,erHead,h] using Nat.le_of_lt_succ t.isLt
    · simp [v,erHead,h]
  · intro z
    funext l
    by_cases h : l = a <;> simp [v,j,i,erDigits,erTail,h]

def erAt (x : ℝ) (w C₀ : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Coprime p q ∧ 0 < q ∧ x = (p : ℝ)/q ∧ 2^w ≤ q^C₀

lemma erSmaller_head [DecidableEq ι] {a : ι} {d w : ι → ℕ}
    {L M N C₀ : ℕ} {x : ι → ℝ} (hp : erAt (x a) (w a) C₀)
    (hN : (2*(64*M*M)*C₀)*(L+erSize d+1) < N) :
    erSmaller (erHead a d) w x N L M (d a+1) := by
  intro r hr hr' κ _ k c hk hL hx
  have h0 (z i) (hi : i ≠ a) : k z i = 0 := by
    exact Nat.eq_zero_of_le_zero ((hk z i).trans (by simp [erHead,hi]))
  obtain ⟨u,hu,hu'⟩ := erUni k c x w a h0 hx hL hp
  have hd : erSize (erHead a d) ≤ erSize d := by
    apply erSize_mono
    intro i
    by_cases hi : i = a <;> simp [erHead,hi]
  have hrr : r ≤ erSize d+1 := hr'.trans (Nat.add_le_add_right (erSize_at d a) _)
  refine ⟨u,(Nat.mul_le_mul_left _ hu).trans_lt ?_,hu'⟩
  calc
    _ ≤ 64*M*M*(r*(2*(L+erSize d+1))*C₀) := by
      gcongr; omega
    _ = r*((2*(64*M*M)*C₀)*(L+erSize d+1)) := by ring
    _ < r*N := Nat.mul_lt_mul_of_pos_left hN hr

end ERSplit
end

section
open Finset

section ERIndex
variable {ι : Type} [Fintype ι]

def erAct (d : ι → ℕ) := Finset.univ.filter fun i => 0 < d i

lemma erAct_mem {d : ι → ℕ} {a : ι} : a ∈ erAct d ↔ 0 < d a := by
  simp [erAct]

def erIndexAt (m C₀ M K : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (d w : ι → ℕ) (x : ι → ℝ) (N L : ℕ),
    (erAct d).card ≤ m →
    (∀ i, 0 < d i → erAt (x i) (w i) C₀ ∧ w i * d i = N) →
    (∀ i j, i ≠ j → 0 < d i → d i ≤ d j → K * d i ≤ d j) →
    K * (L+erSize d+1) < N → erSmall d w x N L M

lemma erSmall_zero {d w : ι → ℕ} {x : ι → ℝ} {M N L : ℕ}
    (h : ¬(erAct d).Nonempty) (hN : 0 < N) : erSmall d w x N L M := by
  intro κ _ k c hk _ hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨0,by simpa [erWt_zero] using hN,?_⟩
  have he (z) : k z = 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero ((hk z i).trans (not_lt.mp fun hi => h ⟨i,erAct_mem.mpr hi⟩))
  simpa [erVal,he,erTerm_zero,erMon_zero] using hy

lemma erSmaller_tail [DecidableEq ι] {d w : ι → ℕ} {x : ι → ℝ}
    {m C₀ M K J N L : ℕ} {a : ι}
    (h : erIndexAt m C₀ (64*M*M) K) (hK : 4*K ≤ J)
    (hm : (erAct d).card ≤ m+1) (ha : 0 < d a)
    (hw : ∀ i, 0 < d i → erAt (x i) (w i) C₀ ∧ w i * d i = N)
    (hs : ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j)
    (hN : J*(L+erSize d+1) < N) :
    erSmaller (erTail a d) w x N L M (d a+1) := by
  intro r hr hr'
  have ht (i) (hi : 0 < (r • erTail a d) i) : i ≠ a ∧ 0 < d i := by
    by_cases h : i = a
    · simp [erTail,h] at hi
    · exact ⟨h,Nat.pos_of_mul_pos_left (a:=r) (by simpa [erTail,h,smul_eq_mul] using hi)⟩
  apply h
  · have hh : erAct (r • erTail a d) ⊂ erAct d := by
      refine ⟨fun i hi => erAct_mem.mpr (ht i (erAct_mem.mp hi)).2,?_⟩
      intro he
      exact (ht a (erAct_mem.mp (he (erAct_mem.mpr ha)))).1 rfl
    have := Finset.card_lt_card hh
    omega
  · intro i hi
    obtain ⟨hne,hp⟩ := ht i hi
    obtain ⟨hx,hw'⟩ := hw i hp
    exact ⟨hx,by simp [erTail,hne,smul_eq_mul,mul_left_comm (w i) r,hw']⟩
  · intro i j hij hi hle
    obtain ⟨hne,hp⟩ := ht i hi
    obtain ⟨hne',_⟩ := ht j (hi.trans_le hle)
    simp only [Pi.smul_apply,erTail,ite_eq_right hne,ite_eq_right hne',smul_eq_mul] at hle ⊢
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ (show K ≤ J by omega)).trans
        (hs i j hij hp (Nat.le_of_mul_le_mul_left hle hr)))
  · rw [erSize_smul]
    have hd : erSize (erTail a d) ≤ erSize d := by
      apply erSize_mono
      intro i
      by_cases hi : i = a <;> simp [erTail,hi]
    have hrr : r ≤ erSize d+1 := hr'.trans (Nat.add_le_add_right (erSize_at d a) _)
    calc
      _ ≤ K*(r*(4*(L+erSize d+1))) := by
        apply Nat.mul_le_mul_left
        have h1 := Nat.mul_le_mul_left r
          (show L+erSize (erTail a d)+r+erSize (erTail a d)+1 ≤ 4*(L+erSize d+1) by omega)
        simp only [mul_add,mul_one] at h1 ⊢
        omega
      _ = r*(4*K*(L+erSize d+1)) := by ring
      _ ≤ r*(J*(L+erSize d+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
      _ < r*N := Nat.mul_lt_mul_of_pos_left hN hr

lemma erIndex (m C₀ M : ℕ) (hM : 0 < M) :
    ∃ K, 0 < K ∧ erIndexAt m C₀ M K := by
  classical
  induction m generalizing M with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro ι _ d w x N L hm _ _ hN
    exact erSmall_zero (fun he => (Nat.not_lt_of_le hm) (Finset.card_pos.mpr he))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hN)
  | succ m ih =>
    obtain ⟨K,hK,h⟩ := ih (64*M*M) (by positivity)
    let J := 4*K + 8*M + 2*(64*M*M)*C₀
    refine ⟨J,by unfold J; omega,?_⟩
    intro ι _ d w x N L hm hw hs hN
    by_cases hact : (erAct d).Nonempty
    · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (erAct d) d hact
      have ha' := erAct_mem.mp ha
      apply erSmall_split (a:=a) hM _ (hw a ha').2
      · exact erSmaller_tail h (by unfold J; omega : 4*K ≤ J) hm ha' hw hs hN
      · exact erSmaller_head (hw a ha').1
          ((Nat.mul_le_mul_right _ (by unfold J; omega : 2*(64*M*M)*C₀ ≤ J)).trans_lt hN)
      · intro r hr i hi hip
        rw [← (hw i hip).2,mul_comm (w i)]
        apply Nat.mul_le_mul_right
        calc
          _ ≤ 4*M*(2*d a) := Nat.mul_le_mul_left _ (by omega)
          _ = 8*M*d a := by ring
          _ ≤ J*d a := Nat.mul_le_mul_right _ (by unfold J; omega)
          _ ≤ d i := hs a i (Ne.symm hi) ha' (hmin i (erAct_mem.mpr hip))
    · exact erSmall_zero hact (Nat.lt_of_le_of_lt (Nat.zero_le _) hN)

end ERIndex
end

section
open Finset

section ERVariance
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d w : ι → ℕ} {N : ℕ}

def erFluct (w : ι → ℕ) (N : ℕ) (u : erBox d) (i : ι) : ℤ :=
  2 * (w i : ℤ) * erDigits u i - N

lemma erFluct_sum (u : erBox d) :
    (∑ i, erFluct w N u i) =
      2 * (erWt w (erDigits u) : ℤ) - (Fintype.card ι : ℤ) * N := by
  simp [erFluct,erWt,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

lemma erFluct_cross (hw : ∀ i, w i*d i = N) (i j : ι) (hij : j ≠ i) :
    ∑ u : erBox d, erFluct w N u i * erFluct w N u j = 0 := by
  let f : erBox d → erBox d := fun u => Function.update u i (u i).rev
  have hf : Function.Involutive f := by
    intro u
    simp [f]
  have hi (u) : erFluct w N (f u) i = -erFluct w N u i := by
    have hh : (erDigits (f u) i : ℤ) + erDigits u i = d i := by
      norm_cast
      simp only [erDigits,f,Function.update_self,Fin.val_rev]
      omega
    have he : (w i : ℤ)*d i = N := by exact_mod_cast hw i
    unfold erFluct
    nlinarith only [congrArg ((w i : ℤ)* ·) hh,he]
  have hj (u) : erFluct w N (f u) j = erFluct w N u j := by
    simp [erFluct,erDigits,f,hij]
  have hh : ∑ u : erBox d, erFluct w N (f u) i * erFluct w N (f u) j =
      ∑ u : erBox d, erFluct w N u i * erFluct w N u j :=
    Equiv.sum_comp (hf.toPerm f) (fun u => erFluct w N u i * erFluct w N u j)
  simp only [hi,hj,neg_mul,Finset.sum_neg_distrib] at hh
  omega

lemma erFluct_diag (hw : ∀ i, w i*d i = N) (i : ι) (u : erBox d) :
    erFluct w N u i * erFluct w N u i ≤ (N:ℤ)^2 := by
  have h : (w i : ℤ)*erDigits u i ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_left _ (erDigits_le u i)).trans (hw i).le
  have h0 : 0 ≤ (w i : ℤ)*erDigits u i := by positivity
  unfold erFluct
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h)]

lemma erVariance (hw : ∀ i, w i*d i = N) :
    (∑ u : erBox d, (∑ i, erFluct w N u i)^2) ≤
      (Fintype.card ι : ℤ) * (Fintype.card (erBox d) : ℤ) * (N:ℤ)^2 := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : ι) : (∑ u : erBox d, ∑ j, erFluct w N u i * erFluct w N u j) ≤
      (Fintype.card (erBox d) : ℤ)*((N:ℤ)*N) := by
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · simpa [sq] using Finset.sum_le_sum (s:=Finset.univ) (fun u _ => erFluct_diag hw i u)
    · exact fun j _ hj => erFluct_cross hw i j hj
    · simp
  simp_rw [show ∀ (u : erBox d) i j, erFluct w N u i * erFluct w N u j = erFluct w N u j * erFluct w N u i from fun _ _ _ => mul_comm _ _]
  simpa [mul_assoc,mul_comm,mul_left_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

abbrev erCentral (P Q V : ℕ) : Prop :=
  2*P*V ≤ P*Q+Q ∧ P*Q ≤ 2*P*V+Q

lemma erOutside (P : ℕ) (u : erBox d)
    (hu : ¬erCentral P (Fintype.card ι * N) (erWt w (erDigits u))) :
    ((Fintype.card ι : ℤ)*N)^2 ≤ (P : ℤ)^2 * (∑ i, erFluct w N u i)^2 := by
  rw [← mul_pow,erFluct_sum]
  have hi : (0:ℤ) ≤ (Fintype.card ι : ℤ)*N := by positivity
  let Q : ℤ := (Fintype.card ι : ℤ)*N
  let V : ℤ := erWt w (erDigits u)
  have he : ¬ (2*(P:ℤ)*V ≤ P*Q+Q ∧ (P:ℤ)*Q ≤ 2*(P:ℤ)*V+Q) := by
    unfold Q V
    exact_mod_cast hu
  change Q^2 ≤ ((P:ℤ)*(2*V-Q))^2
  push Not at he
  by_cases h : 2*(P:ℤ)*V ≤ P*Q+Q
  · have hh := he h
    have ha : Q ≤ -((P:ℤ)*(2*V-Q)) := by linarith
    have hl := pow_le_pow_left₀ hi ha 2
    simpa using hl
  · have ha : Q ≤ (P:ℤ)*(2*V-Q) := by linarith
    exact pow_le_pow_left₀ hi ha 2

def erOutsideBox (d w : ι → ℕ) (P N : ℕ) :=
  Finset.univ.filter fun u : erBox d =>
    ¬erCentral P (Fintype.card ι*N) (erWt w (erDigits u))

lemma erOutside_card {P : ℕ} (hP : 0 < P) (hN : 0 < N)
    (hm : 3*P^2 ≤ Fintype.card ι) (hw : ∀ i, w i*d i = N) :
    3 * (erOutsideBox d w P N).card ≤ Fintype.card (erBox d) := by
  let B := erOutsideBox d w P N
  have hh : (B.card : ℤ)*((Fintype.card ι : ℤ)*N)^2 ≤
      (P:ℤ)^2 * ((Fintype.card ι : ℤ) * (Fintype.card (erBox d) : ℤ) * (N:ℤ)^2) := by
    calc
      _ = ∑ _u ∈ B, ((Fintype.card ι : ℤ)*N)^2 := by simp
      _ ≤ ∑ u ∈ B, (P : ℤ)^2*(∑ i, erFluct w N u i)^2 :=
        Finset.sum_le_sum fun u hu => erOutside P u (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u : erBox d, (P : ℤ)^2*(∑ i, erFluct w N u i)^2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (erVariance hw) (sq_nonneg _)
  let m := Fintype.card ι
  let t := Fintype.card (erBox d)
  have hc : B.card * (m*N)^2 ≤ P^2 * (m*t*N^2) := by exact_mod_cast hh
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P^2*m*N^2 by positivity)
  calc
    _ = B.card * (3*P^2) * m*N^2 := by unfold B; ring
    _ ≤ B.card * m * m*N^2 := by gcongr
    _ = B.card * (m*N)^2 := by ring
    _ ≤ P^2 * (m*t*N^2) := hc
    _ = _ := by unfold t; ring

end ERVariance
end

section
open Finset Matrix

section ERSiegel
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

lemma erBox_card [DecidableEq ι] (d : ι → ℕ) :
    Fintype.card (erBox d) ≤ 2^erSize d := by
  rw [Fintype.card_pi,erSize,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => by
    rw [Fintype.card_fin]; exact (d i).lt_two_pow_self

lemma erVal_exists {d : ι → ℕ} {k : κ → ι → ℕ} (hk : Function.Injective k)
    (hd : ∀ t, k t ≤ d) {c : κ → ℤ} (hc : c ≠ 0) : ∃ y, erVal k c y 0 ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hc
  let A : Fin 1 → κ → ℤ := fun _ => c
  have hh : ((erRaw A).submatrix (fun _ => z) id).det ≠ 0 := by
    simpa [Matrix.det_fin_one,erRaw,A] using hz
  obtain ⟨a,y,ha,_,hy⟩ := erMat_exists hk hd (A:=A) ⟨_,hh⟩
  have h0 : a 0 = 0 := by
    funext i
    exact Nat.eq_zero_of_le_zero ((erSize_at _ _).trans (Nat.le_of_lt_succ (ha 0)))
  exact ⟨y,by simpa [Matrix.det_fin_one,erMat,h0,A] using hy⟩

lemma erSiegel {d : ι → ℕ} {k : κ → ι → ℕ} (hd : ∀ t, k t ≤ d)
    (j : J → ι → ℕ) (h0 : 0 < Fintype.card J)
    (hJ : 2*Fintype.card J ≤ Fintype.card κ) (hκ : Fintype.card κ ≤ 2^erSize d) :
    ∃ c : κ → ℤ, c ≠ 0 ∧ erNorm c ≤ 2^(3*erSize d) ∧
      ∀ l, erVal k c 1 (j l) = 0 := by
  let _ : SeminormedAddCommGroup (Matrix J κ ℤ) := Matrix.seminormedAddCommGroup
  let A : Matrix J κ ℤ := Matrix.of fun l t => erCh (k t) (j l)
  have hA : ‖A‖ ≤ (2:ℝ)^erSize d := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro l t
    simp only [A,Matrix.of_apply,Int.norm_eq_abs,Int.cast_natCast,Nat.abs_cast]
    exact_mod_cast (erCh_bound (k t) (j l)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (erSize_mono (hd t)))
  obtain ⟨v,hv,hz,hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by omega) h0
  have hlt : (Fintype.card J : ℝ) < Fintype.card κ := by
    exact_mod_cast (by omega : Fintype.card J < Fintype.card κ)
  have hle : (Fintype.card J : ℝ)/(Fintype.card κ-Fintype.card J : ℝ) ≤ 1 := by
    rw [div_le_one (sub_pos.mpr hlt)]
    have hh : 2*(Fintype.card J : ℝ) ≤ Fintype.card κ := by exact_mod_cast hJ
    linarith
  have hb' : ‖v‖ ≤ (2:ℝ)^(2*erSize d) := by
    calc
      _ ≤ _ := hb
      _ ≤ (Fintype.card κ : ℝ)*max 1 ‖A‖ := by
        apply Real.rpow_le_self_of_one_le _ hle
        have h1 : (1:ℝ) ≤ Fintype.card κ := by
          exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
        exact one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _)
      _ ≤ (2:ℝ)^erSize d * (2:ℝ)^erSize d :=
        mul_le_mul (by exact_mod_cast hκ) (max_le (one_le_pow₀ (by norm_num)) hA)
          (le_trans zero_le_one (le_max_left _ _)) (by positivity)
      _ = _ := by rw [← pow_add,two_mul]
  have hnv : erNorm v ≤ 2^(3*erSize d) := by
    calc
      _ ≤ ∑ _ : κ, 2^(2*erSize d) := by
        apply Finset.sum_le_sum
        intro t _
        have hh := (norm_le_pi_norm v t).trans hb'
        rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
        exact_mod_cast hh
      _ = Fintype.card κ * 2^(2*erSize d) := by simp
      _ ≤ 2^erSize d * 2^(2*erSize d) := Nat.mul_le_mul_right _ hκ
      _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨v,hv,hnv,?_⟩
  intro l
  have he := congrFun hz l
  simp only [Matrix.mulVec_apply_eq_sum,A,Matrix.of_apply,Pi.zero_apply] at he
  simp only [erVal,erTerm,erMon_one,mul_one]
  simp_rw [mul_comm _ (v _)] at he
  exact_mod_cast he

lemma erAux [DecidableEq ι] {d w : ι → ℕ} {P N : ℕ} (hP : 2 ≤ P) (hN : 0 < N)
    (hm : 3*P^2 ≤ Fintype.card ι) (hw : ∀ i, w i*d i = N) :
    ∃ (κ : Type) (_ : Fintype κ) (k : κ → ι → ℕ) (c : κ → ℤ),
      Fintype.card κ ≤ 2^erSize d ∧ (∀ t, k t ≤ d) ∧
      (∀ t, erCentral P (Fintype.card ι*N) (erWt w (k t))) ∧
      erNorm c ≤ 2^(3*erSize d) ∧ (∃ y, erVal k c y 0 ≠ 0) ∧
      ∀ u, erVal k c 1 u ≠ 0 → erCentral P (Fintype.card ι*N) (erWt w u) := by
  let B := erOutsideBox d w P N
  let C := Bᶜ
  let k : C → ι → ℕ := fun t => erDigits t.val
  let j : B → ι → ℕ := fun t => erDigits t.val
  have hκ : Fintype.card C ≤ 2^erSize d := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ C).trans (erBox_card d)
  have hJ : 2*Fintype.card B ≤ Fintype.card C := by
    rw [Fintype.card_coe,Fintype.card_coe]
    have hb : 3*B.card ≤ Fintype.card (erBox d) :=
      erOutside_card (by omega : 0 < P) hN hm hw
    have hc : B.card+C.card = _ := Finset.card_add_card_compl B
    omega
  have h0 : 0 < Fintype.card B := by
    let u : erBox d := fun _ => 0
    rw [Fintype.card_coe, Finset.card_pos]
    refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    have hm' : 0 < Fintype.card ι := lt_of_lt_of_le (by positivity) hm
    have hlt := Nat.mul_lt_mul_of_pos_right (show 1 < P by omega) (Nat.mul_pos hm' hN)
    simpa [u,erCentral,erWt,erDigits] using hlt
  have hd : ∀ t, k t ≤ d := fun t => erDigits_le t.val
  obtain ⟨c,hc,hL,hj⟩ := erSiegel hd j h0 hJ hκ
  have hk : Function.Injective k := fun _ _ he => Subtype.ext (erDigits_inj d he)
  refine ⟨C,inferInstance,k,c,hκ,hd,?_,hL,erVal_exists hk hd hc,?_⟩
  · intro t
    have ht := Finset.mem_compl.mp t.property
    by_contra hn
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  · intro u hu
    have hud := erVal_ne_le hu hd
    let z : erBox d := fun i => ⟨u i,Nat.lt_succ_of_le (hud i)⟩
    by_contra hn
    have hz : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact hu (hj ⟨z,hz⟩)

end ERSiegel
end

section
open Finset
section ERTaylor
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

lemma erTaylor_one {k d : ℕ} (h : k ≤ d) (x : ℝ) :
    x^k = ∑ z : Fin (d+1), (k.choose z.val : ℝ) * (x-1)^z.val := by
  let f (z : ℕ) := (k.choose z : ℝ)*(x-1)^z
  calc
    _ = (x-1+1)^k := by simp
    _ = ∑ z ∈ range (k+1), f z := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i _
      simp [f,mul_comm]
    _ = ∑ z ∈ range (d+1), f z := by
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h _))
      intro z _ hz
      have hh : k < z := by rw [Finset.mem_range] at hz; omega
      simp [f,Nat.choose_eq_zero_of_lt hh]
    _ = _ := (Fin.sum_univ_eq_sum_range f _).symm

lemma erTaylor_mon {k d : ι → ℕ} (h : k ≤ d) (x : ι → ℝ) :
    erMon x k = ∑ z : erBox d,
      (erCh k (erDigits z) : ℝ) * erMon (x-1) (erDigits z) := by
  rw [erMon]
  simp_rw [fun i => erTaylor_one (h i) (x i)]
  rw [Fintype.prod_sum]
  simp only [erMon,erDigits,erCh,Pi.sub_apply,Pi.one_apply,Nat.cast_prod,
    Finset.prod_mul_distrib]

lemma erTaylor {k : κ → ι → ℕ} {d : ι → ℕ} (h : ∀ t, k t ≤ d)
    (c : κ → ℤ) (x : ι → ℝ) (u : ι → ℕ) :
    erVal k c x u = ∑ z : erBox d,
      erCh (u+erDigits z) u * erVal k c 1 (u+erDigits z) * erMon (x-1) (erDigits z) := by
  simp only [erVal, erTerm,erMon_one,mul_one]
  simp_rw [fun t => erTaylor_mon (show k t-u ≤ d from tsub_le_self.trans (h t)) x]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro t _
  have hh : (erCh (k t) u : ℝ) * erCh (k t-u) (erDigits z) =
      (erCh (u+erDigits z) u : ℝ) * erCh (k t) (u+erDigits z) := by
    exact_mod_cast erCh_mul (k t) u (erDigits z)
  linear_combination (c t : ℝ) * erMon (x-1) (erDigits z) * hh

lemma erVal_bound_one {k : κ → ι → ℕ} {d : ι → ℕ} (h : ∀ t, k t ≤ d)
    (c : κ → ℤ) (u : ι → ℕ) :
    |erVal k c 1 u| ≤ (erNorm c : ℝ) * (2:ℝ)^erSize d := by
  simp only [erVal,erTerm,erMon_one,mul_one,erNorm,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  have hh : |(c t : ℝ)| = (c t).natAbs := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [abs_mul,hh,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (by
    exact_mod_cast (erCh_bound (k t) u).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (erSize_mono (h t)))) (by positivity)

lemma erTaylor_max {k : κ → ι → ℕ} {d : ι → ℕ} (h : ∀ t, k t ≤ d)
    {c : κ → ℤ} {x : ι → ℝ} {u : ι → ℕ} (hL : erNorm c ≤ 2^(3*erSize d))
    (hne : erVal k c x u ≠ 0) :
    ∃ z, erVal k c 1 (u+z) ≠ 0 ∧
       |erVal k c x u| ≤ (2:ℝ)^(6*erSize d) * |erMon (x-1) z| := by
  let f (z : erBox d) := (erCh (u+erDigits z) u : ℝ) *
    erVal k c 1 (u+erDigits z) * erMon (x-1) (erDigits z)
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset (erBox d))
    (fun z => |f z|) ⟨fun _ => 0, Finset.mem_univ _⟩
  have hh : |erVal k c x u| ≤ (2:ℝ)^erSize d * |f z| := by
    rw [erTaylor h]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t : erBox d, |f z| := Finset.sum_le_sum hz
      _ = (Fintype.card (erBox d) : ℝ) * |f z| := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast erBox_card d) (abs_nonneg _)
  have hv : erVal k c 1 (u+erDigits z) ≠ 0 := by
    intro he
    simp [f,he,hne] at hh
  have hc : (erCh (u+erDigits z) u : ℝ) ≤ 2^erSize d := by
    exact_mod_cast (erCh_bound _ u).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (erSize_mono (erVal_ne_le hv h)))
  have hb : (erNorm c : ℝ) ≤ (2:ℝ)^(3*erSize d) := by exact_mod_cast hL
  refine ⟨erDigits z,hv,hh.trans ?_⟩
  simp only [f,abs_mul,Nat.abs_cast]
  calc
    _ ≤ (2:ℝ)^erSize d * ((2:ℝ)^erSize d *
      ((2:ℝ)^(3*erSize d) * (2:ℝ)^erSize d) * |erMon (x-1) (erDigits z)|) := by
        gcongr
        exact (erVal_bound_one h c _).trans (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = _ := by
      simp only [← mul_assoc,← pow_add]
      rw [show erSize d + (erSize d + (3*erSize d + erSize d)) = 6*erSize d by omega]

end ERTaylor
end

section
open Finset
section ERUpper
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma erMon_abs {x : ι → ℝ} (u : ι → ℕ) {A : ℝ} (hx : ∀ i, |x i| ≤ A) :
    |erMon x u| ≤ A^erSize u := by
  rw [erMon,Finset.abs_prod,erSize,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

lemma erMon_small {x : ι → ℝ} {w : ι → ℕ} {a : ℝ} {K : ℕ}
    (ha : 0 ≤ a) (hx : ∀ i, |x i-1|^K * a^(w i) ≤ 1) (u : ι → ℕ) :
    |erMon (x-1) u|^K * a^erWt w u ≤ 1 := by
  rw [erMon,Finset.abs_prod,← Finset.prod_pow,erWt,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro i _; positivity
  intro i _
  rw [abs_pow,Pi.sub_apply,Pi.one_apply,pow_right_comm,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (hx i)

lemma erWt_central_large {P m N V H : ℕ} (hP : 4 ≤ P) (hm : 8 ≤ m)
    (hV : V < N) (hc : erCentral P (m*N) (V+H)) :
    m*N ≤ 4*H := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P by omega)
  have h1 : 8*N ≤ m*N := Nat.mul_le_mul_right _ hm
  have h2 := Nat.mul_le_mul_left P h1
  have h3 := Nat.mul_le_mul_right (m*N) hP
  nlinarith only [hc.2,h2,h3,Nat.mul_le_mul_left P hV.le]

lemma erUpper {k : κ → ι → ℕ} {d w : ι → ℕ} {x : ι → ℝ}
    {K P N : ℕ} {a : ℝ} {c : κ → ℤ} {u : ι → ℕ}
    (ha : 2 ≤ a) (hx : ∀ i, |x i| ≤ 2) (hsmall : ∀ i, |x i-1|^K * a^(w i) ≤ 1)
    (hP : 4 ≤ P) (hm : 8 ≤ Fintype.card ι)
    (hd : ∀ t, k t ≤ d) (hL : erNorm c ≤ 2^(3*erSize d))
    (hc : ∀ t, erVal k c 1 t ≠ 0 → erCentral P (Fintype.card ι * N) (erWt w t))
    (hu : erWt w u < N) (hne : erVal k c x u ≠ 0) :
    ∃ H, Fintype.card ι*N ≤ 4*H ∧
      |erMon x u * erVal k c x u|^K * a^H ≤ a^(7*erSize d*K) := by
  classical
  obtain ⟨z,hz,hb⟩ := erTaylor_max hd hL hne
  have hcz := hc _ hz
  rw [erWt_add] at hcz
  refine ⟨erWt w z,erWt_central_large hP hm hu hcz,?_⟩
  have h0 : 0 ≤ a := by linarith
  have h1 : |erMon x u| ≤ (2:ℝ)^erSize d := (erMon_abs u hx).trans
    (pow_le_pow_right₀ (by norm_num) (erSize_mono (erVal_ne_le hne hd)))
  have h2 : |erMon x u * erVal k c x u| ≤ a^(7*erSize d) * |erMon (x-1) z| := by
    rw [abs_mul]
    calc
      _ ≤ (2:ℝ)^erSize d * ((2:ℝ)^(6*erSize d) * |erMon (x-1) z|) :=
         mul_le_mul h1 hb (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_add,show erSize d+6*erSize d = 7*erSize d by omega]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha _) (abs_nonneg _)
  calc
    _ ≤ (a^(7*erSize d) * |erMon (x-1) z|)^K * a^erWt w z :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 _) (by positivity)
    _ = a^(7*erSize d*K) * (|erMon (x-1) z|^K * a^erWt w z) := by
      rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (erMon_small h0 hsmall z)

end ERUpper
end

section
open Finset
section ERLower
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def erProd (u k : ι → ℕ) := ∏ i, (u i)^(k i)

lemma erProd_add (u k l : ι → ℕ) :
    erProd u (k+l) = erProd u k * erProd u l := by
  simp [erProd,pow_add,Finset.prod_mul_distrib]

lemma erProd_pos {u : ι → ℕ} (h : ∀ i, 0 < u i) (k : ι → ℕ) :
    0 < erProd u k :=
  Finset.prod_pos fun i _ => Nat.pow_pos (h i)

lemma erProd_mono {u k d : ι → ℕ} (h : ∀ i, 0 < u i) (hk : k ≤ d) :
    erProd u k ≤ erProd u d :=
  Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right (h i) (hk i)

lemma erProd_height {u w : ι → ℕ} {a P : ℕ} (h : ∀ i, (u i)^P ≤ a^(w i))
    (d : ι → ℕ) :
    erProd u d ^ P ≤ a^erWt w d := by
  rw [erProd,← Finset.prod_pow,erWt,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [pow_right_comm,pow_mul]
  exact Nat.pow_le_pow_left (h i) _

lemma erProd_clear {u v w y : ι → ℕ} {a b : ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    (k : ι → ℕ) :
    erMon x k * erProd v k * (b:ℝ)^erWt y k =
      (erProd u k : ℝ) * (a:ℝ)^erWt w k := by
  simp only [erMon,erProd,erWt,Nat.cast_prod,Nat.cast_pow,
    ← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow,hx]

lemma erProd_extend {u v w y k d : ι → ℕ} {a b A B : ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    (hd : k ≤ d) (hA : A ≤ erWt w k) (hB : erWt y k ≤ B) :
    ∃ z : ℕ, erMon x k * ((erProd v d : ℝ)*(b:ℝ)^B) = (a:ℝ)^A * z := by
  refine ⟨erProd u k * erProd v (d-k) * b^(B-erWt y k) * a^(erWt w k - A),?_⟩
  have he : erProd v d = erProd v k * erProd v (d-k) := by
    rw [← erProd_add,add_tsub_cancel_of_le hd]
  have hb : (b:ℝ)^B = (b:ℝ)^erWt y k * (b:ℝ)^(B-erWt y k) := by
    rw [← pow_add,Nat.add_sub_of_le hB]
  have ha : (a:ℝ)^erWt w k = (a:ℝ)^A * (a:ℝ)^(erWt w k - A) := by
    rw [← pow_add,Nat.add_sub_of_le hA]
  have hh := erProd_clear hx k
  rw [ha] at hh
  rw [he,hb]
  push_cast
  linear_combination (erProd v (d-k) : ℝ) * (b:ℝ)^(B-erWt y k) * hh

lemma erVal_clear {u v w y d : ι → ℕ} {a b A B : ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    {k : κ → ι → ℕ} (hd : ∀ t, k t ≤ d)
    (hA : ∀ t, A ≤ erWt w (k t)) (hB : ∀ t, erWt y (k t) ≤ B)
    (c : κ → ℤ) (p : ι → ℕ) :
    ∃ z : ℤ, erMon x p * erVal k c x p * ((erProd v d : ℝ)*(b:ℝ)^B) = (a:ℝ)^A * z := by
  choose z hz using fun t => erProd_extend hx (hd t) (hA t) (hB t)
  refine ⟨∑ t, c t * erCh (k t) p * z t,?_⟩
  simp only [erVal,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_left_comm (erMon x p),erTerm_scale]
  linear_combination (c t : ℝ) * (erCh (k t) p : ℝ) * hz t

lemma erVal_lower {u v w y d : ι → ℕ} {a b A B : ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    (hv : ∀ i, 0 < v i) (hb : 0 < b) (hx0 : ∀ i, 0 < x i)
    {k : κ → ι → ℕ} (hd : ∀ t, k t ≤ d)
    (hA : ∀ t, A ≤ erWt w (k t)) (hB : ∀ t, erWt y (k t) ≤ B)
    {c : κ → ℤ} {p : ι → ℕ} (hne : erVal k c x p ≠ 0) :
    (a:ℝ)^A ≤ |erMon x p * erVal k c x p| * ((erProd v d : ℝ)*(b:ℝ)^B) := by
  obtain ⟨z,hz⟩ := erVal_clear hx hd hA hB c p
  have hm : 0 < erMon x p := Finset.prod_pos fun i _ => pow_pos (hx0 i) _
  have hp := erProd_pos hv d
  have hu : 0 < (erProd v d : ℝ)*(b:ℝ)^B := by positivity
  have hn : z ≠ 0 := by
    intro he
    have hh := mul_ne_zero (mul_ne_zero hm.ne' hne) hu.ne'
    exact hh (by rw [hz,he, Int.cast_zero,mul_zero])
  have h1 : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr hn
  conv_rhs =>
    arg 2
    rw [← abs_of_pos hu]
  rw [← abs_mul,hz,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)^A)]
  exact le_mul_of_one_le_right (by positivity) h1

lemma erProd_max {a b : ℕ} {u w y k d : ι → ℕ}
    (ha : 2 ≤ a) (hu : ∀ i, 0 < u i)
    (hy : ∀ i, b^(y i) ≤ 2*u i*a^(w i)) (hd : k ≤ d) :
    b^erWt y k ≤ a^(erSize d + erWt w k) * erProd u d := by
  calc
    _ ≤ 2^erSize k * erProd u k * a^erWt w k := by
      simp only [erWt,erProd,erSize,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      intro i _
      rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (hy i) _
    _ ≤ a^erSize d * erProd u d * a^erWt w k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul ((Nat.pow_le_pow_left ha _).trans
        (Nat.pow_le_pow_right (by omega : 0 < a) (erSize_mono hd))) (erProd_mono hu hd))
    _ = _ := by rw [pow_add]; ring

end ERLower
end

section
open Finset
section ERConflict
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma erComparison {a F T : ℝ} {D A B P K H Q : ℕ}
    (ha : 1 < a) (_hf : 0 ≤ F) (ht : 0 ≤ T)
    (hu : F^K*a^H ≤ a^(7*D*K))
    (hl : a^A ≤ F*(a^(D+B)*T)) (hh : T^P ≤ a^(2*Q)) :
    (A*K+H)*P ≤ ((8*D+B)*K)*P + 2*Q*K := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have h1 : a^(A*K+H) ≤ a^((8*D+B)*K) * T^K := by
    calc
      _ = (a^A)^K * a^H := by rw [pow_add,pow_mul]
      _ ≤ (F*(a^(D+B)*T))^K * a^H :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
      _ = (F^K*a^H) * a^((D+B)*K) * T^K := by
        rw [mul_pow,mul_pow,pow_mul]
        ring
      _ ≤ a^(7*D*K) * a^((D+B)*K) * T^K := by gcongr
      _ = _ := by rw [← pow_add]; congr 2; ring
  apply (pow_le_pow_iff_right₀ ha).mp
  calc
    _ = (a^(A*K+H))^P := by rw [pow_mul]
    _ ≤ (a^((8*D+B)*K) * T^K)^P := pow_le_pow_left₀ (by positivity) h1 _
    _ = a^((8*D+B)*K*P) * (T^P)^K := by rw [mul_pow,pow_mul _ _ P,pow_right_comm T]
    _ ≤ a^((8*D+B)*K*P) * (a^(2*Q))^K := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add]

lemma erConflict_arith {D A B K H Q : ℕ} (hK : 0 < K) (hQ : 0 < Q)
    (hd : 100*K*D ≤ Q) (hh : Q ≤ 4*H)
    (hA : erCentral (1000*K) Q A) (hB : erCentral (1000*K) Q B)
    (hc : (A*K+H)*(1000*K) ≤ ((8*D+B)*K)*(1000*K) + 2*Q*K) : False := by
  have h1 : 1000*K*B ≤ 1000*K*A + Q := by nlinarith only [hA.2,hB.1]
  have h2 := Nat.mul_le_mul_right K h1
  have h3 := Nat.mul_le_mul_right K hd
  have h4 := Nat.mul_le_mul_right K hh
  have h5 := Nat.mul_pos hQ hK
  nlinarith only [h2,h3,h4,h5,hc]

lemma erLower {u v w y d : ι → ℕ} {a b : ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (ha : 2 ≤ a) (hb : 0 < b)
    (hx0 : ∀ i, 0 < x i) (hy : ∀ i, b^(y i) ≤ 2*u i*a^(w i))
    {k : κ → ι → ℕ} (hd : ∀ t, k t ≤ d)
    {c : κ → ℤ} {p : ι → ℕ} (hne : erVal k c x p ≠ 0) :
    ∃ s t, (a:ℝ)^erWt w (k s) ≤ |erMon x p * erVal k c x p| *
      ((a:ℝ)^(erSize d + erWt w (k t)) * ((erProd u d : ℝ)*erProd v d)) := by
  obtain ⟨z,hz,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (fun s => erWt w (k s)) ⟨z,hz⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ (fun t => erWt y (k t)) ⟨z,hz⟩
  refine ⟨s,t,(erVal_lower hx hv hb hx0 hd (fun i => hs i (mem_univ _))
    (fun i => ht i (mem_univ _)) hne).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc : (b:ℝ)^erWt y (k t) ≤ (a:ℝ)^(erSize d + erWt w (k t)) * erProd u d := by
    exact_mod_cast erProd_max ha hu hy (hd t)
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans (by ring_nf; exact le_rfl)

lemma erConflict {u v w y d : ι → ℕ} {a b K N : ℕ} {x : ι → ℝ}
    (ha : 2 ≤ a) (hb : 0 < b) (hK : 0 < K) (hN : 0 < N) (hm : 8 ≤ Fintype.card ι)
    (hw : ∀ i, w i*d i = N) (hD : 100*K*erSize d ≤ N)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu' : ∀ i, (u i)^(1000*K) ≤ a^(w i)) (hv' : ∀ i, (v i)^(1000*K) ≤ a^(w i))
    (hx : ∀ i, x i * v i * (b:ℝ)^(y i) = (u i:ℝ) * (a:ℝ)^(w i))
    (hx0 : ∀ i, 0 < x i) (hy : ∀ i, b^(y i) ≤ 2*u i*a^(w i))
    (hx2 : ∀ i, |x i| ≤ 2) (hsmall : ∀ i, |x i-1|^K * (a:ℝ)^(w i) ≤ 1)
    {k : κ → ι → ℕ} (hd : ∀ t, k t ≤ d)
    (hc : ∀ t, erCentral (1000*K) (Fintype.card ι*N) (erWt w (k t)))
    {c : κ → ℤ} (hL : erNorm c ≤ 2^(3*erSize d))
    (hc' : ∀ t, erVal k c 1 t ≠ 0 → erCentral (1000*K) (Fintype.card ι*N) (erWt w t))
    {p : ι → ℕ} (hp : erWt w p < N) (hne : erVal k c x p ≠ 0) : False := by
  obtain ⟨H,hH,h1⟩ := erUpper (by exact_mod_cast ha : (2:ℝ) ≤ a) hx2 hsmall
    (by omega : 4 ≤ 1000*K) hm hd hL hc' hp hne
  obtain ⟨s,t,h2⟩ := erLower hx hu hv ha hb hx0 hy hd hne
  have hw' : erWt w d = Fintype.card ι*N := by simp [erWt,hw]
  have h3 : ((erProd u d : ℝ)*erProd v d)^(1000*K) ≤
      (a:ℝ)^(2*(Fintype.card ι*N)) := by
    rw [mul_pow,two_mul,← hw',pow_add]
    exact_mod_cast Nat.mul_le_mul (erProd_height hu' d) (erProd_height hv' d)
  have hm' : 0 < Fintype.card ι := by omega
  have hh := erComparison (a:=(a:ℝ)) (by exact_mod_cast (by omega : 1 < a))
    (abs_nonneg _) (by positivity) h1 h2 h3
  exact erConflict_arith hK (Nat.mul_pos hm' hN)
    (hD.trans (Nat.le_mul_of_pos_left N hm')) hH (hc s) (hc t) hh

end ERConflict
end

section
open Finset
section ERRatio

lemma erDist {U V : ℕ} {x : ℝ} (h : x * V = U) :
    |x-1| * V = (Nat.dist U V : ℝ) := by
  have he : |x-1| * V = |(U:ℝ)-V| := by
    rw [← h,← sub_one_mul, abs_mul, Nat.abs_cast]
  rw [he]
  rcases Nat.le_total U V with hv|hu
  · rw [Nat.dist_eq_sub_of_le hv,Nat.cast_sub hv, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hv))]
  · rw [Nat.dist_eq_sub_of_le_right hu,Nat.cast_sub hu,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu))]

lemma erAt_approx {U V a n K : ℕ} {x : ℝ}
    (hV : 0 < V) (hne : U ≠ V) (ha : 2 ≤ a)
    (hx : x * V = U) (h : |x-1|^K * (a:ℝ)^n ≤ 1) :
    erAt x n K := by
  let g := U.gcd V
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hV
  let p := U/g
  let q := V/g
  have hp : p*g = U := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq : q*g = V := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hq' : 0 < q := Nat.pos_of_mul_pos_right (b:=g) (by rwa [hq])
  have hn : p ≠ q := by intro e; exact hne (by rw [← hp,← hq,e])
  have hxp : x * q = p := by
    apply mul_right_cancel₀ (by positivity : (g:ℝ) ≠ 0)
    rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,hq,hp,hx]
  refine ⟨p,q,Nat.coprime_div_gcd_div_gcd hg,hq',
    (eq_div_iff (by positivity : (q:ℝ) ≠ 0)).mpr hxp,?_⟩
  have h1 : (1:ℝ) ≤ |x-1| * q := by
    rw [erDist hxp]
    exact_mod_cast Nat.dist_pos_of_ne hn
  have hb : (a:ℝ)^n ≤ q^K := by
    calc
      _ ≤ (|x-1| * q)^K * (a:ℝ)^n :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
      _ = (|x-1|^K * (a:ℝ)^n) * q^K := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h
  exact (Nat.pow_le_pow_left ha n).trans (by exact_mod_cast hb)

lemma erRatio {U V a n K : ℕ} (hU : 0 < U) (hV : 0 < V)
    (hne : U ≠ V) (ha : 2 ≤ a) (hK : 0 < K) (hn : K ≤ n)
    (h : (Nat.dist U V)^K * a^n ≤ V^K) :
    ∃ x : ℝ, x * V = U ∧ 0 < x ∧ V ≤ 2*U ∧ |x| ≤ 2 ∧
      |x-1|^K * (a:ℝ)^n ≤ 1 ∧ erAt x n K := by
  let x := (U:ℝ)/V
  have hx : x * V = U := div_mul_cancel₀ _ (by positivity : (V:ℝ) ≠ 0)
  have hp : 0 < x := by unfold x; positivity
  have hd : 2 * Nat.dist U V ≤ V := by
    apply (Nat.pow_le_pow_iff_left hK.ne').mp
    rw [mul_comm,mul_pow]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ha K).trans
      (Nat.pow_le_pow_right (by omega : 0 < a) hn))).trans h
  have hle : V ≤ 2*U ∧ U ≤ 2*V := by
    rcases Nat.le_total U V with h'|h'
    · rw [Nat.dist_eq_sub_of_le h'] at hd; omega
    · rw [Nat.dist_eq_sub_of_le_right h'] at hd; omega
  have hs : |x-1|^K * (a:ℝ)^n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (V:ℝ)^K)
    rw [mul_right_comm,← mul_pow,erDist hx,one_mul]
    exact_mod_cast h
  refine ⟨x,hx,hp,hle.1,?_,hs,erAt_approx hV hne ha hx hs⟩
  rw [abs_of_pos hp]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < V)
  rw [hx]
  exact_mod_cast hle.2

def erBad (a b K n : ℕ) : Prop :=
  ∃ m u v : ℕ, 0 < u ∧ 0 < v ∧ u^(1000*K) ≤ a^n ∧ v^(1000*K) ≤ a^n ∧
     u*a^n ≠ v*b^m ∧ (Nat.dist (u*a^n) (v*b^m))^K * a^n ≤ (v*b^m)^K

lemma erBad_ratio {a b K n : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hK : 0 < K)
    (hn : K ≤ n) (h : erBad a b K n) :
    ∃ (m u v : ℕ) (x : ℝ), 0 < u ∧ 0 < v ∧
      u^(1000*K) ≤ a^n ∧ v^(1000*K) ≤ a^n ∧
      x * v * (b:ℝ)^m = (u:ℝ) * (a:ℝ)^n ∧ 0 < x ∧ b^m ≤ 2*u*a^n ∧
      |x| ≤ 2 ∧ |x-1|^K * (a:ℝ)^n ≤ 1 ∧ erAt x n K := by
  obtain ⟨m,u,v,hu,hv,hu',hv',hne,hc⟩ := h
  have ha0 : 0 < a := by omega
  obtain ⟨x,hx,hx0,hb',hx2,hs,hq⟩ := erRatio (by positivity) (by positivity) hne ha hK hn hc
  refine ⟨m,u,v,x,hu,hv,hu',hv',?_,hx0,?_,hx2,hs,hq⟩
  · push_cast at hx
    rwa [mul_assoc]
  · rw [mul_assoc]
    exact (Nat.le_mul_of_pos_left _ hv).trans hb'

end ERRatio
end

section
open Finset
section ERChoose

lemma erChoose (m T J : ℕ) {p : ℕ → Prop} (hp : ∀ t, ∃ n ≥ t, p n) :
    ∃ S : Finset ℕ, S.card = m ∧ (∀ i ∈ S, T ≤ i ∧ p i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → J*i ≤ j := by
  induction m generalizing T with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨n,hn,hp'⟩ := hp T
    obtain ⟨S,hs,hS,hJ⟩ := ih (J*n+n+1)
    have hne : n ∉ S := by intro h; have := (hS n h).1; omega
    refine ⟨insert n S, by rw [Finset.card_insert_of_notMem hne,hs],?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ⟨hn,hp'⟩
      · exact ⟨le_trans (by omega) (hS i hi).1,(hS i hi).2⟩
    · intro i hmem j hj hij
      rcases Finset.mem_insert.mp hmem with rfl|hi
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · omega
        · have := (hS j hj).1; omega
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · have := (hS i hi).1; omega
        · exact hJ i hi j hj hij

variable {ι : Type} [Fintype ι]

lemma erChoose_size {w d : ι → ℕ} {R N : ℕ}
    (hm : 0 < Fintype.card ι) (hw : ∀ i, w i*d i = N)
    (ht : ∀ i, R*Fintype.card ι ≤ w i) :
    R * erSize d ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = ∑ i, R*Fintype.card ι*d i := by
      rw [erSize,← Finset.mul_sum]
      ring
    _ ≤ ∑ i, w i*d i := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (ht i)
    _ = _ := by simp [hw]

lemma erChoose_degrees {K J : ℕ} (hK : 0 < K)
    (hm : 0 < Fintype.card ι) {w : ι → ℕ}
    (hinj : Function.Injective w)
    (ht : ∀ i, (100*K+5*J+1)*Fintype.card ι ≤ w i)
    (hs : ∀ i j, w i < w j → J*w i ≤ w j) :
    ∃ (d : ι → ℕ) (N : ℕ), 0 < N ∧ (∀ i, w i*d i = N) ∧
       100*K*erSize d ≤ N ∧ J*(3*erSize d+erSize d+1) < N ∧
       ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j := by
  classical
  let d := fun i => ∏ j ∈ Finset.univ.erase i, w j
  let N := ∏ j, w j
  have hp (i) : 0 < w i := lt_of_lt_of_le (by positivity) (ht i)
  have hN : 0 < N := Finset.prod_pos fun i _ => hp i
  have hd (i) : w i*d i = N := Finset.mul_prod_erase Finset.univ w (Finset.mem_univ _)
  have hb := erChoose_size hm hd ht
  have hD : 0 < erSize d := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hm
    exact (Nat.pos_of_mul_pos_left (a:=w i) (by rwa [hd])).trans_le (erSize_at d i)
  refine ⟨d,N,hN,hd,(Nat.mul_le_mul_right _ (by omega)).trans hb,?_,?_⟩
  · have hh := Nat.mul_le_mul_left J hD
    nlinarith only [hh,hb,hD,Nat.zero_le (100*K*erSize d)]
  · intro i j hij hi hle
    have hg : w j ≤ w i := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left (w j) hle).trans (by rw [hd,hd])) hi
    have hg' := hs j i (lt_of_le_of_ne hg (fun he => hij (hinj he.symm)))
    apply Nat.le_of_mul_le_mul_left _ (hp j)
    rw [← mul_assoc,mul_comm (w j) J,hd]
    exact (Nat.mul_le_mul_right _ hg').trans (hd i).le

lemma erChoose_index {K J m : ℕ} (hJ : erIndexAt m K 1 J)
    {d w : ι → ℕ} {x : ι → ℝ} {N : ℕ} (hm : Fintype.card ι = m)
    (hw : ∀ i, w i*d i = N)
    (hs : ∀ i j, i ≠ j → 0 < d i → d i ≤ d j → J*d i ≤ d j)
    (hN : J*(3*erSize d+erSize d+1) < N)
    (hx : ∀ i, erAt (x i) (w i) K) :
    erSmall d w x N (3*erSize d) 1 :=
  hJ d w x N _ ((Finset.card_le_univ _).trans hm.le)
    (fun i _ => ⟨hx i,hw i⟩) hs hN

end ERChoose
end

section
open Finset Filter

lemma erBad_bounded {a b K : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hK : 0 < K) :
    ¬∀ t, ∃ n ≥ t, erBad a b K n := by
  classical
  intro hp
  let m := 3*(1000*K)^2+8
  obtain ⟨J,_,hJ⟩ := erIndex m K 1 (by decide)
  obtain ⟨S,hS,hT,hs⟩ := erChoose m ((100*K+5*J+1)*m) J hp
  let w : S → ℕ := fun i => i.val
  have hm : Fintype.card S = m := (Fintype.card_coe S).trans hS
  have hm' : 8 ≤ Fintype.card S := by rw [hm]; unfold m; omega
  have hm0 : 0 < Fintype.card S := by omega
  have ht (i : S) : (100*K+5*J+1)*Fintype.card S ≤ w i := by
    rw [hm]; exact (hT i i.property).1
  have hwK (i : S) : K ≤ w i := (show K ≤ 100*K+5*J+1 by omega).trans
    ((Nat.le_mul_of_pos_right (100*K+5*J+1) hm0).trans (ht i))
  obtain ⟨d,N,hN,hw,hD,hN',hsep⟩ := erChoose_degrees hK hm0
    (show Function.Injective w from fun _ _ he => Subtype.ext he) ht
    (fun i j h => hs i i.property j j.property h)
  choose y u v x hu hv hu' hv' hx hx0 hy hx2 hsmall hxq using
    fun i : S => erBad_ratio ha hb hK (hwK i) (hT i i.property).2
  obtain ⟨κ,hκ,k,c,_,hd,hc,hL,hne,hc'⟩ :=
    erAux (by omega : 2 ≤ 1000*K) hN (by rw [hm]; unfold m; omega) hw
  obtain ⟨p,hp',hp''⟩ := erChoose_index hJ hm hw hsep hN' hxq k c hd hL hne
  rw [one_mul] at hp'
  exact erConflict ha hb hK hN hm' hw hD hu hv hu' hv' hx hx0 hy hx2 hsmall hd hc hL hc' hp' hp''

theorem er_height_gap {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n in Filter.atTop, ∀ m u v : ℕ, 0 < u → 0 < v →
      u^(1000*K) ≤ a^n → v^(1000*K) ≤ a^n → u*a^n ≠ v*b^m →
      (v*b^m)^K < (Nat.dist (u*a^n) (v*b^m))^K * a^n := by
  by_contra h
  rw [Filter.not_eventually,Filter.frequently_atTop] at h
  push Not at h
  exact erBad_bounded ha (by omega : 0 < b) hK h
end

section EPKLanding
open Finset

def epkCentral (E : Finset epLabel) (r : ℕ) (t : ℤ) :=
  (r:ℤ) ≤ t ∧ t+r ≤ epWeight E

def epkTrim (H i : ℕ) := 2^i / 2^H

def epkInterior (D : Finset ℕ) (H i : ℕ) (t : ℤ) :=
  epkCentral (epgCut D i) (epkTrim H i) t

def epkOk (D : Finset ℕ) (H i : ℕ) :=
  ∀ x : ℕ, 2^i ≤ x → x + 2 * epkTrim H i ≤ epWeight (epCoins D 0 x) + 1

variable {D : Finset ℕ}

lemma epk_zero_surplus (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (x : ℕ) (hx : 1 ≤ x) : x ≤ epWeight (epCoins D 0 x) + 1 := by
  have hi : (1:ℚ) ≤ x := by exact_mod_cast hx
  have h1 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hi)
  have h2 : 0 ≤ ∑ d ∈ D, ((epNext d 0 x:ℚ) - x) * (d - 1 : ℚ)⁻¹ := by
    apply sum_nonneg
    intro d hm
    have hh := hd d hm
    have h3 : (3:ℚ) ≤ d := by exact_mod_cast hh
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ep_le_next hh 0 x))
      (inv_nonneg.mpr (by linarith))
  have h3 := ep_sum_exact D 0 x hd
  simp only [pow_zero,one_mul] at h3
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold epWeight
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h1,h2,h3]

lemma epk_landing_aux {r : ℕ} {E F : Finset epLabel} (h : E ⊆ F)
    (hs : ∀ a ∈ F \ E, ∃ U ⊆ F, (∀ b ∈ U, epValue b < epValue a) ∧
       epValue a + 2*r ≤ epWeight U + 1)
    {t : ℤ} (ht : epkCentral F r t) :
    ∃ V ⊆ F \ E, epkCentral E r (t - epWeight V) := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    by_cases hEq : E = F
    · subst F
      exact ⟨∅,empty_subset _,by simpa [epWeight] using ht⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image _ epValue
      (show (F \ E).Nonempty from sdiff_nonempty.mpr
        (fun h' => hEq (Finset.Subset.antisymm h h')))
    obtain ⟨haF,haE⟩ := mem_sdiff.mp ha
    have hsub : E ⊆ F.erase a :=
      fun b hb => mem_erase.mpr ⟨fun he => haE (he ▸ hb),h hb⟩
    have hv (b : epLabel) (hb : b ∈ F \ E) :
        ∃ U ⊆ F.erase a, (∀ c ∈ U, epValue c < epValue b) ∧
        epValue b + 2*r ≤ epWeight U + 1 := by
      obtain ⟨U,hU,hU',hh⟩ := hs b hb
      refine ⟨U,?_,hU',hh⟩
      intro c hc
      exact mem_erase.mpr ⟨fun he => (hU' c hc).not_ge
        ((hmax _ hb).trans (congrArg epValue he.symm).le),hU hc⟩
    have hi : F.erase a \ E ⊆ F \ E :=
      fun b hb => mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩
    have iht (z : ℤ) := @ih _ (erase_ssubset haF) hsub (fun b hb => hv b (hi hb)) z
    by_cases hsmall : t + r ≤ epWeight (F.erase a)
    · obtain ⟨V,hV,hh⟩ := iht t ⟨ht.1,hsmall⟩
      exact ⟨V,hV.trans hi,hh⟩
    obtain ⟨U,hU,_,hm⟩ := hv a ha
    have hl := ep_weight_mono hU
    have hw : epWeight (F.erase a) + epValue a = epWeight F := sum_erase_add _ _ haF
    obtain ⟨V,hV,hv'⟩ := iht (t-epValue a)
      (by unfold epkCentral at ht ⊢; omega)
    have hna : a ∉ V := fun hx => (mem_erase.mp (mem_sdiff.mp (hV hx)).1).1 rfl
    have he : epWeight (insert a V) = epValue a + epWeight V := sum_insert hna
    refine ⟨_,insert_subset ha (hV.trans hi),?_⟩
    rwa [he,Nat.cast_add,← sub_sub]

lemma epk_landing (hd : ∀ d ∈ D, 3 ≤ d) {i j r : ℕ} (h : i ≤ j)
    (hok : ∀ x : ℕ, 2^i ≤ x → x + 2*r ≤ epWeight (epCoins D 0 x) + 1)
    {t : ℤ} (ht : epkCentral (epgCut D j) r t) :
    ∃ V ⊆ epgCut D j \ epgCut D i, epkCentral (epgCut D i) r (t - epWeight V) := by
  refine epk_landing_aux (epg_cut_mono D h) (fun a ha => ?_) ht
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
  obtain ⟨h₃,_,h₄⟩ := (ep_mem hd).mp h₁
  refine ⟨epCoins D 0 (epValue a), ep_mono _ _ h₄.le,
     fun _ hp => ((ep_mem hd).mp hp).2.2,hok _ ?_⟩
  exact le_of_not_gt (fun hl => h₂ ((ep_mem hd).mpr ⟨h₃,Nat.zero_le _,hl⟩))

lemma epk_full (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    {j : ℕ} {t : ℤ} (ht : epkCentral (epgCut D j) 0 t) :
    (epgWords (epgCut D j) t).Nonempty := by
  obtain ⟨V,hV,hm⟩ := epk_landing hd (Nat.zero_le j)
    (by simpa using epk_zero_surplus hd hs) ht
  refine ⟨V,epg_mem.mpr ⟨hV.trans sdiff_subset,?_⟩⟩
  simp only [epkCentral,epg_cut_zero hd,epWeight,sum_empty,Nat.cast_zero] at hm
  unfold epWeight
  omega

end EPKLanding

section EPKWeight
open Finset

def epkFloor (D : Finset ℕ) (w : epgWeight) (K : ℝ) :=
  1 ≤ K ∧ ∀ i j, i ≤ j → ∀ V ⊆ epgCut D j \ epgCut D i, 1 ≤ K^(j-i) * w V

def epkStep (D : Finset ℕ) (w : epgWeight) (b : ℝ) (G H h i : ℕ) :=
  h ≤ i ∧ ∀ t : ℤ, epkInterior D G i t →
    ∃ F ⊆ (epgCut D i \ epgCut D (i-h)).powerset,
       b^h ≤ ∑ V ∈ F, w V ∧
       ∀ V ∈ F, epkInterior D H (i-h) (t - epWeight V)

variable {D : Finset ℕ} {w : epgWeight} {A K b : ℝ}

lemma epk_small_lower (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hk : epkFloor D w K)
    {i : ℕ} {t : ℤ} (ht : epkCentral (epgCut D i) 0 t) :
    1 ≤ K^i * epgM w (epgCut D i) t := by
  obtain ⟨V,hV⟩ := epk_full hd hs ht
  have hh := hk.2 0 i (Nat.zero_le i) V (by simpa [epg_cut_zero hd] using (epg_mem.mp hV).1)
  have hp := zero_lt_one.trans_le hk.1
  rw [Nat.sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (single_le_sum (f:=w)
    (fun U _ => hw.nonneg U) hV) (by positivity))

lemma epk_combine (hw : epgRegular D w A) {i j : ℕ} (h : i ≤ j)
    (t : ℤ) {B R : ℝ} (hr : 0 ≤ R) {F : Finset (Finset epLabel)}
    (hf : F ⊆ (epgCut D j \ epgCut D i).powerset)
    (hf' : ∀ V ∈ F, B ≤ R * epgM w (epgCut D i) (t - epWeight V)) :
    B * ∑ V ∈ F, w V ≤ A * R * epgM w (epgCut D j) t := by
  rw [epg_sum_split (epg_cut_mono D h),mul_sum,mul_sum]
  have ha := hw.Apos
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf (fun V _ _ =>
    mul_nonneg (mul_nonneg ha.le hr) (sum_nonneg (fun _ _ => hw.nonneg _))))
  apply sum_le_sum
  intro V hv
  have hv' : Disjoint V (epgCut D i) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp ((mem_powerset.mp (hf hv)) hp)).2
  apply (mul_le_mul_of_nonneg_right (hf' V hv) (hw.nonneg V)).trans
  rw [epgM, mul_sum, sum_mul, mul_sum]
  apply sum_le_sum
  intro U hu
  exact (show R * w U * w V = R * (w U * w V) by ring).trans_le
    ((mul_le_mul_of_nonneg_left (hw.low _ _ _ (epg_mem.mp hu).1 hv') hr).trans_eq (by ring))

lemma epk_force (hw : epgRegular D w A) (hk : epkFloor D w K)
    {i j : ℕ} (h : i ≤ j) (t : ℤ) {V : Finset epLabel}
    (hv : V ⊆ epgCut D j \ epgCut D i) {B R : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hctrl : B ≤ R * epgM w (epgCut D i) (t - epWeight V)) :
    B ≤ A * R * K^(j-i) * epgM w (epgCut D j) t := by
  have hp := zero_lt_one.trans_le hk.1
  have hh := epk_combine hw h t hr
    (singleton_subset_iff.mpr (mem_powerset.mpr hv))
    (B:=B) (by simpa)
  rw [sum_singleton] at hh
  apply (le_mul_of_one_le_right hb (hk.2 i j h V hv)).trans
  rw [show B * (K^(j-i) * w V) = K^(j-i) * (B * w V) by ring]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end EPKWeight

section EPKGreedy
open Finset

variable {D : Finset ℕ} {w : epgWeight} {A K b : ℝ} {G H h : ℕ}

lemma epk_skip {i j : ℕ} (hj : j+H ≤ i)
    {t : ℤ} (ht : epkInterior D H i t) :
    epkCentral (epgCut D i) (epkTrim G j) t := by
  have hh : epkTrim G j ≤ epkTrim H i := by
    refine (Nat.div_le_self _ _).trans ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj
  unfold epkInterior epkCentral at ht
  unfold epkCentral
  omega

lemma epk_trim_zero {i : ℕ} {t : ℤ} (ht : epkInterior D H i t) :
    epkCentral (epgCut D i) 0 t := by
  unfold epkInterior epkCentral at ht
  unfold epkCentral
  omega

lemma epk_next (hd : ∀ d ∈ D, 3 ≤ d) (hw : epgRegular D w A)
    (hk : epkFloor D w K) (hb : 0 < b)
    {i j : ℕ} (hj : j+H ≤ i) (hok : epkOk D G j) (hst : epkStep D w b G H h j)
    {s : ℕ} (hle : s*h ≤ j-h)
    (hm : ∀ t : ℤ, epkInterior D H (j-h) t →
       b^(s*h) ≤ A^(2*s) * K^(j-h-s*h) * epgM w (epgCut D (j-h)) t)
    {t : ℤ} (ht : epkInterior D H i t) :
    b^((s+1)*h) ≤ A^(2*(s+1)) * K^(i-(s+1)*h) * epgM w (epgCut D i) t := by
  have ha := hw.Apos
  have hp := zero_lt_one.trans_le hk.1
  have hji : j ≤ i := by omega
  obtain ⟨V,hV,ht'⟩ := epk_landing hd hji hok (epk_skip hj ht)
  obtain ⟨F,hF,hF',hs⟩ := hst.2 _ ht'
  have hjh := hst.1
  have hj' : j-h ≤ j := by omega
  have hx := epk_combine hw hj' (t-epWeight V)
    (by positivity : 0 ≤ A^(2*s)*K^(j-h-s*h)) hF (fun U hu => hm _ (hs U hu))
  have hy : b^((s+1)*h) ≤
      A*(A^(2*s)*K^(j-h-s*h))*epgM w (epgCut D j) (t-epWeight V) := by
    rw [Nat.add_mul,one_mul,pow_add]
    exact (mul_le_mul_of_nonneg_left hF' (by positivity)).trans hx
  apply (epk_force hw hk hji t hV (by positivity) (by positivity) hy).trans_eq
  rw [show 2*(s+1) = 2*s+2 by omega,
      show i-(s+1)*h = (j-h-s*h)+(i-j) by rw [Nat.add_mul,one_mul]; omega,
      pow_add A,pow_add K]
  ring

lemma epk_card_upper {S : Finset ℕ} {i j : ℕ} (h : S ⊆ range (i+1)) :
    S.card ≤ (S.filter (fun z => z ≤ j)).card + (i-j) := by
  rw [← card_filter_add_card_filter_not (s:=S) (p:=fun z => z ≤ j)]
  apply Nat.add_le_add_left
  have hs : S.filter (fun z => ¬ z ≤ j) ⊆ Ico (j+1) (i+1) := by
    intro z hz
    obtain ⟨hz',h'⟩ := mem_filter.mp hz
    exact mem_Ico.mpr ⟨by omega,mem_range.mp (h hz')⟩
  simpa [Nat.card_Ico] using card_le_card hs

lemma epk_last {S : Finset ℕ} {i : ℕ} (h : S ⊆ range (i+1)) (hcard : H < S.card) :
    ∃ j ∈ S, j+H ≤ i ∧
      ∀ h ≤ j, S.card ≤ (S.filter (fun z => z ≤ j-h)).card + (h+H) := by
  let T := S.filter fun z => z+H ≤ i
  have ht : S.card ≤ T.card + H := by
    have hu : S.filter (fun z => ¬ z+H ≤ i) ⊆ Ico (i+1-H) (i+1) := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      exact mem_Ico.mpr ⟨by omega,mem_range.mp (h h₁)⟩
    have h₃ := card_le_card hu
    rw [Nat.card_Ico] at h₃
    unfold T
    rw [← card_filter_add_card_filter_not (s:=S) (p:=fun z => z+H ≤ i)]
    omega
  have hn : T.Nonempty := card_pos.mp (by omega)
  let j := T.max' hn
  obtain ⟨hj,hj'⟩ := mem_filter.mp (T.max'_mem hn)
  refine ⟨j,hj,hj',?_⟩
  intro u hu
  have he : T ⊆ range (j+1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hz))
  have ha := epk_card_upper (j:=j-u) he
  have hb : (T.filter (fun z => z ≤ j-u)).card ≤ (S.filter (fun z => z ≤ j-u)).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  omega

end EPKGreedy

section EPKIterate
open Finset Filter

def epkOften (D : Finset ℕ) (w : epgWeight) (b : ℝ) :=
  ∀ r : ℕ, 1 ≤ r → ∃ G H h : ℕ, 3 ≤ H ∧ r*(H+1) ≤ h ∧
    ∀ᶠ i in atTop, ∃ S ⊆ range (i+1), r*i ≤ r*S.card + i ∧
      ∀ j ∈ S, epkOk D G j ∧ epkStep D w b G H h j

variable {D : Finset ℕ} {w : epgWeight} {A K b : ℝ} {G H h : ℕ}

lemma epk_iterate (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hk : epkFloor D w K) (hb : 0 < b) (hh : 0 < h)
    {i : ℕ} {S : Finset ℕ} (hS : S ⊆ range (i+1))
    (hstep : ∀ j ∈ S, epkOk D G j ∧ epkStep D w b G H h j) :
    ∃ s : ℕ, s*h ≤ i ∧ S.card ≤ H+s*(h+H) ∧ ∀ t, epkInterior D H i t →
      b^(s*h) ≤ A^(2*s) * K^(i-s*h) * epgM w (epgCut D i) t := by
  induction i using Nat.strong_induction_on generalizing S with
  | ind i ih =>
    by_cases hcard : S.card ≤ H
    · refine ⟨0,by simp,by simpa,fun t ht => ?_⟩
      simpa using epk_small_lower hd hs hw hk (epk_trim_zero ht)
    obtain ⟨j,hj,hj',hcount⟩ := epk_last hS (lt_of_not_ge hcard)
    obtain ⟨ho,hs'⟩ := hstep j hj
    have hhj := hs'.1
    let T := S.filter (fun z => z ≤ j-h)
    have hT : T ⊆ range (j-h+1) :=
      fun z hz => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hz).2)
    obtain ⟨s,h₁,h₂,h₃⟩ := ih (j-h) (by omega) hT (fun z hz => hstep z (mem_filter.mp hz).1)
    have hc : S.card ≤ T.card + (h+H) := hcount h hhj
    refine ⟨s+1,?_,?_,fun t ht => epk_next hd hw hk hb hj' ho hs' h₁ h₃ ht⟩
    · rw [Nat.add_mul,one_mul]
      omega
    · rw [Nat.add_mul,one_mul]
      omega

lemma epk_scale {r i s n : ℕ} (hr : 1 ≤ r) (hi : r*H ≤ i)
    (hh : r*(H+1) ≤ h) (hle : s*h ≤ i) (hs : n ≤ H+s*(h+H)) (hc : r*i ≤ r*n+i) :
    r*(2*s+(i-s*h)) ≤ 5*i := by
  have hh' : r*s*H + r*s ≤ i := by
    have ha := (Nat.mul_le_mul_left s hh).trans hle
    convert ha using 1
    ring
  have h₂ := Nat.mul_le_mul_left r hs
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_add] at h₂
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_left_comm r 2, ← Nat.mul_assoc r s h]
  omega

end EPKIterate

section EPKFactor
open Finset Filter

variable {D : Finset ℕ} {w : epgWeight} {A K b L : ℝ} {G H h : ℕ}

lemma epk_grow (ha : 1 ≤ A) (hk : 1 ≤ K) (hl : 1 < L) (hb : L < b)
    {r i s h : ℕ} (hr : 1 ≤ r) (hr' : (A*K*b)^5 ≤ (b/L)^r)
    (hi : r*(2*s+(i-s*h)) ≤ 5*i) (hs : s*h ≤ i)
    {M : ℝ} (hp : 0 ≤ M) (hm : b^(s*h) ≤ A^(2*s) * K^(i-s*h) * M) :
    L^i ≤ M := by
  have ha' := zero_lt_one.trans_le ha
  have hk' := zero_lt_one.trans_le hk
  have hl' := zero_lt_one.trans hl
  have hb' := zero_lt_one.trans (hl.trans hb)
  have hc : 1 ≤ A*K*b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ha hk) (hl.trans hb).le
  have h₁ : (A*K*b)^(2*s+(i-s*h)) ≤ (b/L)^i := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : r ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm _ r, ← pow_mul _ i, Nat.mul_comm i r]
    apply (pow_le_pow_right₀ hc hi).trans
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hr' _
  have h₂ : A ≤ A*K*b := (le_mul_of_one_le_right ha'.le hk).trans
    (le_mul_of_one_le_right (by positivity) (hl.trans hb).le)
  have h₃ : K*b ≤ A*K*b := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) ha
  apply le_of_mul_le_mul_left _ (show 0 < (b/L)^i from by positivity)
  calc
    (b/L)^i*L^i = b^i := by rw [← mul_pow,div_mul_cancel₀ _ hl'.ne']
    _ = b^(s*h) * b^(i-s*h) := by rw [← pow_add,Nat.add_sub_of_le hs]
    _ ≤ A^(2*s) * K^(i-s*h) * M * b^(i-s*h) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (A^(2*s) * (K*b)^(i-s*h)) * M := by rw [mul_pow]; ring
    _ ≤ (A*K*b)^(2*s+(i-s*h)) * M := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ ha'.le h₂ _)
        (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)) hp
    _ ≤ (b/L)^i * M := mul_le_mul_of_nonneg_right h₁ hp

lemma epk_central {i t} (hh : 3 ≤ H) (ht : (2:ℤ)^i ≤ 8 * t)
    (hu : (2:ℤ)^i ≤ 8 * ((epWeight (epgCut D i):ℤ)-t)) : epkInterior D H i t := by
  have h₁ : (epkTrim H i:ℤ) * 8 ≤ (2:ℤ)^i := by
    have hh' : 8 ≤ (2:ℕ)^H := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    exact_mod_cast (Nat.mul_le_mul_left (epkTrim H i) hh').trans (Nat.div_mul_le_self (2^i) (2^H))
  unfold epkInterior epkCentral
  omega

lemma epk_large (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hk : epkFloor D w K)
    (hl : 1 < L) (hb : L < b) (ho : epkOften D w b) :
    ∀ᶠ i in atTop, ∀ t, (2:ℤ)^i ≤ 8 * t → (2:ℤ)^i ≤ 8 * ((epWeight (epgCut D i):ℤ)-t) →
      L^i ≤ epgM w (epgCut D i) t := by
  have hl' := zero_lt_one.trans hl
  have hb' := zero_lt_one.trans (hl.trans hb)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((A*K*b)^5) ((one_lt_div hl').mpr hb)
  have hr' : (A*K*b)^5 ≤ (b/L)^(r+1) :=
    hr.le.trans (pow_le_pow_right₀ ((one_lt_div hl').mpr hb).le (by omega))
  obtain ⟨G,H,h,hh,hh',ho'⟩ := ho (r+1) (by omega)
  filter_upwards [ho', eventually_ge_atTop ((r+1)*H)] with i hi hi'
  obtain ⟨S,hS,hc,hstep⟩ := hi
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh'
  obtain ⟨s,h₁,h₂,h₃⟩ := epk_iterate hd hs hw hk hb' hpos hS hstep
  intro t ht hu
  exact epk_grow hw.one hk.1 hl hb (by omega : 1 ≤ r+1) hr'
    (epk_scale (by omega) hi' hh' h₁ h₂ hc) h₁ (epg_nonneg hw.nonneg _ _)
    (h₃ _ (epk_central hh ht hu))

end EPKFactor

section EPKMatch
open Finset Filter

def epkUpper (D : Finset ℕ) (w : epgWeight) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∃ C : ℝ, 1 ≤ C ∧
    ∀ i t, t < (2:ℤ)^i → epgR w D ∅ t ≤ C * b^i

def epkLower (D : Finset ℕ) (w : epgWeight) (a : ℝ) :=
  ∀ b : ℝ, 1 < b → b < a → epkOften D w b

def epkDescent (D : Finset ℕ) :=
  ∀ r : ℕ, 1 ≤ r → ∀ G₀ : ℕ, ∃ G ≥ G₀, ∀ᶠ i in atTop,
    ∃ S ⊆ range (i+1), r*i ≤ r*S.card + i ∧ ∀ j ∈ S, epkOk D G j

def epkMany (D : Finset ℕ) (w : epgWeight) (a : ℝ) :=
  ∀ b : ℝ, 1 < b → b < a → ∀ r : ℕ, 1 ≤ r →
    ∃ G₀ : ℕ, ∀ G ≥ G₀, ∃ H h : ℕ, 3 ≤ H ∧ r*(H+1) ≤ h ∧
      ∀ᶠ i in atTop, ∃ S ⊆ range (i+1), r*i ≤ r*S.card + i ∧
        ∀ j ∈ S, epkStep D w b G H h j

variable {D : Finset ℕ} {w : epgWeight} {A K a b L : ℝ}

lemma epk_lower (hd : epkDescent D) (hm : epkMany D w a) : epkLower D w a := by
  intro b hb hb' r hr
  obtain ⟨G₀,hG⟩ := hm b hb hb' (4*r) (by omega)
  obtain ⟨G,hG',hgd⟩ := hd (4*r) (by omega) G₀
  obtain ⟨H,h,hh,hh',hgm⟩ := hG G hG'
  refine ⟨G,H,h,hh,(Nat.mul_le_mul_right _ (by omega : r ≤ 4*r)).trans hh',?_⟩
  filter_upwards [hgd,hgm,eventually_ge_atTop (2*r)] with i hi hi' hi''
  obtain ⟨S,hS,hS',hS''⟩ := hi
  obtain ⟨T,hT,hT',hT''⟩ := hi'
  refine ⟨S ∩ T,inter_subset_left.trans hS,?_,fun j hj =>
    ⟨hS'' j (mem_inter.mp hj).1,hT'' j (mem_inter.mp hj).2⟩⟩
  have ha := card_le_card (union_subset hS hT)
  rw [card_range] at ha
  have hb₁ := card_union_add_card_inter S T
  have hc : S.card + T.card ≤ (i+1)+(S ∩ T).card := hb₁ ▸ Nat.add_le_add_right ha _
  have he := Nat.mul_le_mul_left r hc
  simp only [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_assoc,Nat.mul_assoc] at hS' hT'
  omega

lemma epk_all (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hk : epkFloor D w K)
    (hl : 1 < L) (hb : L < b) (ho : epkOften D w b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i t, (2:ℤ)^i ≤ 8 * t →
      (2:ℤ)^i ≤ 8 * ((epWeight (epgCut D i):ℤ)-t) → L^i ≤ C * epgM w (epgCut D i) t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (epk_large hd hs hw hk hl hb ho)
  have hc : 1 ≤ L * K := one_le_mul_of_one_le_of_one_le hl.le hk.1
  have hl' := zero_lt_one.trans hl
  refine ⟨(L*K)^N,one_le_pow₀ hc,fun i t ht hu => ?_⟩
  have hp := epg_nonneg hw.nonneg (epgCut D i) t
  rcases le_total N i with hi|hi
  · exact (hN i hi t ht hu).trans (le_mul_of_one_le_left hp (one_le_pow₀ hc))
  have hs' := epk_small_lower hd hs hw hk (epk_trim_zero (epk_central (le_refl 3) ht hu))
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hi) hp)
  rw [mul_pow,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hs'

theorem epk_matching (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hk : epkFloor D w K)
    (ha : 1 < a) (hu : epkUpper D w a) (hl : epkLower D w a) :
    epgMatching D w := by
  intro q hq
  have hq' := zero_lt_one.trans hq
  have ha' := zero_lt_one.trans ha
  obtain ⟨L,hL,hL'⟩ := exists_between (max_lt ha (div_lt_self ha' hq))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  obtain ⟨b,hb,hb'⟩ := exists_between hL'
  obtain ⟨C,hC,hC'⟩ := epk_all hd hs hw hk h₁ hb (hl b (h₁.trans hb) hb')
  obtain ⟨E,hE,hE'⟩ := hu (L*q) ((div_lt_iff₀ hq').mp h₂)
  have hl' := zero_lt_one.trans h₁
  refine ⟨L,max C E,hC.trans (le_max_left _ _),h₁,hq,fun i t ht => ?_,fun i t ht ht' => ?_⟩
  · exact (hE' _ _ ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact (hC' _ _ ht ht').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (epg_nonneg hw.nonneg _ _))

end EPKMatch

section EPKHeight
open Real Finset Filter

variable {a d : ℕ} {C : ℝ}

lemma epk_height_aux {x y z p B : ℝ} (hx : 0 < x) (_hy : 0 < y)
    (hp : 0 < p) (hz : 0 ≤ z)
    (he : x ≤ y+z) (hw : z*p ≤ B*x) (hb : (2*B)^2 ≤ p) (hb' : 1 ≤ 2*B)
    {r : ℕ} (ht : y^(2*r) < z^(2*r)*x) : p^r ≤ x := by
  have hb₁ : 2*B ≤ p := (le_self_pow₀ hb' (by decide : (2:ℕ) ≠ 0)).trans hb
  have hy₁ : x ≤ 2*y := by
    have hu := mul_le_mul_of_nonneg_right hb₁ hx.le
    have hh : 2*z ≤ x := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    linarith
  have h₁ : (x*p)^(2*r) ≤ (2*z*p)^(2*r)*x := by
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hy₁ hp.le) _).trans
    rw [mul_pow,mul_pow, mul_pow, mul_pow]
    nlinarith only [mul_lt_mul_of_pos_left ht
      (show 0 < (2:ℝ)^(2*r) * p^(2*r) by positivity)]
  have h₂ : (x*p)^(2*r) ≤ (2*B*x)^(2*r)*x := h₁.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) hx.le)
  rw [mul_pow x, mul_pow (2*B)] at h₂
  have h₃ : p^(2*r) ≤ (2*B)^(2*r)*x := by
    apply le_of_mul_le_mul_left _ (pow_pos hx (2*r))
    linarith only [h₂]
  rw [pow_mul, pow_mul, ← pow_mul p, Nat.mul_comm, pow_mul, sq] at h₃
  exact le_of_mul_le_mul_left (h₃.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hb _) hx.le)) (pow_pos hp r)

lemma epk_escape_large (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 0 ≤ C)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) {r : ℕ} (hr : 1 ≤ r) :
    ∃ N M : ℕ, ∀ n ≥ N, ∀ m ≥ M, ‖n • eaRay a d‖ ≤ C/(a:ℝ)^m → r*m ≤ n := by
  let B : ℝ := d*log d*C+1
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd'' := log_pos hd'
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have ha'' : 0 < a := by omega
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt ((2*B)^2) ha'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (er_height_gap ha hd (2*r) (by omega))
  refine ⟨N+1,M,fun n hn m hm ht => ?_⟩
  obtain ⟨j,hj⟩ := ea_power_approx ha hd n
  have hn' := hN n (by omega) j 1 1 (by decide) (by decide)
    (by rw [one_pow]; exact Nat.pow_pos ha'') (by rw [one_pow]; exact Nat.pow_pos ha'')
    (by simpa using hind n j (by omega))
  rw [one_mul,one_mul] at hn'
  let z : ℝ := (Nat.dist (a^n) (d^j):ℕ)
  have he : (a:ℝ)^n ≤ (d:ℝ)^j + z := by
    unfold z
    exact_mod_cast (show a^n ≤ d^j + Nat.dist (a^n) (d^j) by unfold Nat.dist; omega)
  have hw : z*(a:ℝ)^m ≤ B*(a:ℝ)^n := by
    apply (mul_le_mul_of_nonneg_right hj (by positivity)).trans
    have h₁ := (le_div_iff₀ (by positivity)).mp ht
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ (d:ℝ)*(a:ℝ)^n * log d by positivity)
    unfold B
    linarith only [h₂,show 0 ≤ (a:ℝ)^n by positivity]
  have h₃ : ((a:ℝ)^m)^r ≤ (a:ℝ)^n := epk_height_aux (by positivity) (by positivity)
    (by positivity) (by unfold z; positivity) he hw
    (hM.le.trans (pow_le_pow_right₀ ha'.le hm)) (by linarith) (by unfold z; exact_mod_cast hn')
  rw [← pow_mul,Nat.mul_comm] at h₃
  exact (pow_le_pow_iff_right₀ ha').mp h₃

def epkSlow (x : UnitAddCircle) (a : ℕ) (C : ℝ) :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, 1 ≤ M ∧ ∀ n > 0, ∀ m ≥ M, ‖n • x‖ ≤ C/(a:ℝ)^m → r*m ≤ n

lemma epk_escape (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 0 ≤ C)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) : epkSlow (eaRay a d) a C := by
  intro r hr
  obtain ⟨N,M,h⟩ := epk_escape_large ha hd hc hind hr
  obtain ⟨q,hq,hq'⟩ := exists_min_image (Icc 1 (N+1)) (fun n => ‖n • eaRay a d‖)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hp := norm_pos_iff.mpr (ea_not_torsion ha hd hind q (mem_Icc.mp hq).1)
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (C/‖q • eaRay a d‖) ha'
  refine ⟨K+M+1,by omega,?_⟩
  intro n hn m hm ht
  by_cases hN : N ≤ n
  · exact h n hN m (by omega) ht
  have h' := (hq' n (mem_Icc.mpr ⟨hn,by omega⟩)).trans ht
  have hu := (le_div_iff₀ (by positivity)).mp h'
  have hv := (div_lt_iff₀ hp).mp (hK.trans_le (pow_le_pow_right₀ ha'.le (by omega : K ≤ m)))
  linarith

end EPKHeight

section EPKRecord
open Finset

lemma epk_minimum (x : UnitAddCircle) {N : ℕ} (hN : 0 < N) :
    ∃ Q : ℕ, EARecord x Q ∧ Q ≤ N ∧ ∀ n : ℕ, 0 < n → n ≤ N → ‖Q • x‖ ≤ ‖n • x‖ := by
  obtain ⟨z,hz,hz'⟩ := exists_min_image (Icc 1 N) (fun n => ‖n • x‖)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  have he : ∃ q : ℕ, 0 < q ∧ ‖q • x‖ ≤ ‖z • x‖ :=
    ⟨z,(mem_Icc.mp hz).1,le_rfl⟩
  let Q := Nat.find he
  have hQ : 0 < Q ∧ ‖Q • x‖ ≤ ‖z • x‖ := Nat.find_spec he
  have hu : Q ≤ N := (Nat.find_min' he (show 0 < z ∧ ‖z • x‖ ≤ ‖z • x‖ from
    ⟨(mem_Icc.mp hz).1,le_rfl⟩)).trans (mem_Icc.mp hz).2
  refine ⟨Q,⟨hQ.1,fun i hi hiq => ?_⟩,hu,
    fun n hn hn' => hQ.2.trans (hz' n (mem_Icc.mpr ⟨hn,hn'⟩))⟩
  exact hQ.2.trans_lt (lt_of_not_ge (fun h => Nat.find_min he hiq ⟨hi,h⟩))

variable {x : UnitAddCircle} {Q N : ℕ}

lemma epk_short_count (hq : EARecord x Q) {S : Finset ℕ}
    (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ i ∈ S, ‖(i+m) • x‖ ≤ δ)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i < j+Q) :
    (S.card:ℝ) ≤ 1 + 4*Q*δ := by
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity
  choose g hg hn' using fun i : ℕ => ea_lift ((i+m) • x)
  let f (i : ℕ) := 2*(Q:ℝ)*g i
  have hh (i : ℕ) (hi : i ∈ S) : |g i| ≤ δ := (hn' _).trans_le (hs i hi)
  have hsp : ∀ i ∈ S, ∀ j ∈ S, f i - f j ≤ 4*Q*δ := by
    intro i hi j hj
    have hu : g i - g j ≤ 2*δ := by
      have := abs_le.mp (hh i hi)
      have := abs_le.mp (hh j hj)
      linarith
    unfold f
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) Q)]
  have he (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hji : j < i) : 1 ≤ |f i - f j| := by
    have h₁ := ea_spacing hq (show 0 < i-j by omega) (by have := hl i hi j hj; omega)
    have h₂ : ‖(i-j) • x‖ ≤ |g i-g j| := by
      have h' := ea_norm_cast (g i-g j)
      rw [AddCircle.coe_sub,hg,hg] at h'
      rw [sub_nsmul x hji.le,←sub_eq_add_neg]
      simpa only [add_smul,add_sub_add_right_eq_sub] using h'
    unfold f
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(Q:ℝ))]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j| := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [abs_sub_comm]; exact he _ hj _ hi hlt
    · exact he _ hi _ hj hlt
  linarith [ea_span f (by norm_num : (0:ℝ)<1) hsp hsep hn]

lemma epk_same_div {i j : ℕ} (hp : 0 < Q) (h : i/Q = j/Q) : i < j+Q := by
  have hi := Nat.mod_add_div i Q
  have hj := Nat.mod_add_div j Q
  rw [h] at hi
  have := Nat.mod_lt i hp
  omega

lemma epk_block_count (hq : EARecord x Q) {S : Finset ℕ}
    (m : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ i ∈ S, ‖(i+m) • x‖ ≤ δ) (hl : S ⊆ range (N+1)) :
    (S.card:ℝ) ≤ ((N/Q+1:ℕ):ℝ) * (1 + 4*Q*δ) := by
  let T (k : ℕ) := S.filter fun i => i/Q = k
  have hh : S ⊆ (range (N/Q+1)).biUnion T := by
    intro i hi
    have h₁ : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (hl hi))
    exact mem_biUnion.mpr ⟨i/Q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁)),
      mem_filter.mpr ⟨hi,rfl⟩⟩
  have he : S.card ≤ ∑ k ∈ range (N/Q+1), (T k).card :=
    (card_le_card hh).trans card_biUnion_le
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_sum]
  have hv : ∀ k ∈ range (N/Q+1), ((T k).card:ℝ) ≤ 1 + 4*Q*δ := by
    intro k _
    apply epk_short_count hq m hd (fun i hi => hs i (mem_filter.mp hi).1)
    exact fun i hi j hj => epk_same_div hq.1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hv

end EPKRecord

section EPKVisits
open Finset

variable {x : UnitAddCircle} {a d Q N H r : ℕ} {C : ℝ}

def epkNear (x : UnitAddCircle) (a : ℕ) (C : ℝ) (H n : ℕ) :=
  ∃ m ≥ H, ‖(n+m) • x‖ ≤ C/(a:ℝ)^m

lemma epk_series (ha : 2 ≤ a) (hc : 0 ≤ C) (hh : 1 ≤ H) (hr : 0 < r)
    (ht : 8*(r:ℝ)*C ≤ (a:ℝ)^H) (Q : ℕ) :
    (r:ℝ)*(∑ m ∈ Ico H (Q/r+1), (1 + 4*(Q:ℝ)*(C/(a:ℝ)^m))) ≤ 2*Q := by
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,mul_add]
  have h₁ : r * (Ico H (Q/r+1)).card ≤ Q := by
    rw [Nat.card_Ico]
    exact (Nat.mul_le_mul_left r (Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left hh (Q/r)))).trans (Nat.mul_div_le Q r)
  have h₂ : (r:ℝ) * (Ico H (Q/r+1)).card ≤ Q := by exact_mod_cast h₁
  have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h₃ : (r:ℝ)*(4*(Q:ℝ)*(2*C/(a:ℝ)^H)) ≤ Q := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) Q)]
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ea_decay (H:=H) (B:=Q/r+1) ha hc)
      (show 0 ≤ 4*(Q:ℝ) by positivity)) (Nat.cast_nonneg (α:=ℝ) r)
  linarith

lemma epk_visits (ha : 2 ≤ a) (hc : 0 ≤ C) (hh : 1 ≤ H) (hr : 0 < r)
    (ht : 8*(r:ℝ)*C ≤ (a:ℝ)^H)
    (hq : EARecord x Q) (hQ : Q ≤ 2*N)
    {S : Finset ℕ} (hS : S ⊆ range (N+1))
    (hv : ∀ n ∈ S, ∃ m ∈ Ico H (Q/r+1), ‖(n+m) • x‖ ≤ C/(a:ℝ)^m) :
    r*S.card ≤ 6*N := by
  let T (m : ℕ) := eaSet S (fun n => ‖(n+m) • x‖ ≤ C/(a:ℝ)^m)
  let R := Ico H (Q/r+1)
  have hh' : S ⊆ R.biUnion T := by
    intro n hn
    obtain ⟨m,hm,hm'⟩ := hv n hn
    exact mem_biUnion.mpr ⟨m,hm,ea_mem.mpr ⟨hn,hm'⟩⟩
  have he : S.card ≤ ∑ m ∈ R, (T m).card := (card_le_card hh').trans card_biUnion_le
  let L := N/Q+1
  have h₁ : ∀ m ∈ R, ((T m).card:ℝ) ≤ (L:ℝ) * (1 + 4*Q*(C/(a:ℝ)^m)) :=
    fun m _ => epk_block_count hq m (by positivity)
      (fun _ hn => (ea_mem.mp hn).2) (fun _ hn => hS (ea_mem.mp hn).1)
  have h₂ : (S.card:ℝ) ≤ (L:ℝ) * (∑ m ∈ R, (1 + 4*Q*(C/(a:ℝ)^m))) := by
    apply (Nat.cast_le.mpr he).trans
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum h₁
  have h₃ : L*Q ≤ 3*N := by
    unfold L
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self N Q
    omega
  have h₄ : (L:ℝ)*Q ≤ 3*N := by exact_mod_cast h₃
  have h₅ := mul_le_mul_of_nonneg_left (epk_series ha hc hh hr ht Q) (Nat.cast_nonneg (α:=ℝ) L)
  unfold R at h₂
  have : (r:ℝ)*S.card ≤ 6*N := by
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) r)]
  exact_mod_cast this

theorem epk_few (ha : 2 ≤ a) (hc : 0 ≤ C) (hs : epkSlow x a C) (hr : 1 ≤ r) :
    ∃ H ≥ 1, ∀ N > 0, ∀ S ⊆ range (N+1), (∀ n ∈ S, epkNear x a C H n) →
      r*S.card ≤ N := by
  obtain ⟨M,hM,hM'⟩ := hs (6*r) (by omega)
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (8*(((6*r:ℕ):ℝ))*C) ha'
  let H := K+M
  have hh : M ≤ H := by unfold H; omega
  have ht := hK.le.trans (pow_le_pow_right₀ ha'.le (by unfold H; omega : K ≤ H))
  refine ⟨H,by omega,?_⟩
  intro N hN S hS hv
  obtain ⟨Q,hq,hQ,hu⟩ := epk_minimum x (by omega : 0 < 2*N)
  have he : ∀ n ∈ S, ∃ m ∈ Ico H (Q/(6*r)+1), ‖(n+m) • x‖ ≤ C/(a:ℝ)^m := by
    intro n hn
    obtain ⟨m,hm,hl⟩ := hv n hn
    have h₁ := hM' (n+m) (by omega) m (by omega) hl
    have h₂ := mem_range.mp (hS hn)
    rw [Nat.mul_assoc] at h₁
    have h₃ : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
    have h₄ := hM' Q hq.1 m (by omega) ((hu (n+m) (by omega) (by omega)).trans hl)
    refine ⟨m,mem_Ico.mpr ⟨hm,Nat.lt_succ_of_le ?_⟩,hl⟩
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    exact h₄
  have hh' := epk_visits ha hc (hM.trans hh) (by omega : 0 < 6*r) ht
    hq hQ hS he
  rw [Nat.mul_assoc] at hh'
  omega

end EPKVisits

section EPKFailure
open Finset

def epkIndex (a G j : ℕ) := Nat.clog a (epkTrim G j)

variable {a d G H i j x : ℕ} {D : Finset ℕ}

lemma epk_power_trim (h : G ≤ j) : epkTrim G j = 2^(j-G) :=
  Nat.pow_div h (by decide)

lemma epk_at (ha : 2 ≤ a) (h : G ≤ j) :
    2^(j-G) ≤ a^(epkIndex a G j) ∧ a^(epkIndex a G j) ≤ a * 2^(j-G) := by
  rw [epkIndex,epk_power_trim h]
  exact ⟨Nat.le_pow_clog ha _,by simpa [epNext] using ea_next_upper (x:=2^(j-G)) ha (by positivity)⟩

lemma epk_delay (ha : 2 ≤ a) (hh : a^(H+1) < 2^G) (hj : G ≤ j)
    (hx : 2^j ≤ x) : epkIndex a G j + H ≤ Nat.clog a x := by
  apply le_of_lt
  rw [Nat.lt_clog_iff_pow_lt ha,pow_add]
  calc
    _ ≤ (a*2^(j-G))*a^H := Nat.mul_le_mul_right _ (epk_at ha hj).2
    _ = 2^(j-G)*a^(H+1) := by rw [pow_succ]; ring
    _ < 2^(j-G)*2^G := Nat.mul_lt_mul_of_pos_left hh (by positivity)
    _ = 2^j := Nat.pow_sub_mul_pow _ hj
    _ ≤ x := hx

lemma epk_near_index (ha : 2 ≤ a) (hj : G ≤ j)
    (h : epkIndex a G i = epkIndex a G j) (hi : G ≤ i) : i < j+a := by
  by_contra! hle
  have h₁ := (epk_at ha hi).1
  rw [h] at h₁
  have h₂ := h₁.trans (epk_at ha hj).2
  have h₃ : a * 2^(j-G) < 2^(i-G) := by
    apply (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity : 0 < 2^(j-G))).trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma epk_index_count (ha : 2 ≤ a) {S : Finset ℕ} (h : ∀ j ∈ S, G ≤ j) :
    S.card ≤ a * (S.image (epkIndex a G)).card := by
  have hv : ∀ q ∈ S.image (epkIndex a G),
      (S.filter (fun j => epkIndex a G j = q)).card ≤ a := by
    intro q hq
    let T := S.filter fun j => epkIndex a G j = q
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hq
    have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
    let j := T.min' hn
    obtain ⟨hj,hj'⟩ := mem_filter.mp (T.min'_mem hn)
    have hl : T ⊆ Ico j (j+a) := by
      intro z hz
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      exact mem_Ico.mpr ⟨min'_le _ _ hz,epk_near_index ha (h j hj) (he.trans hj'.symm) (h z hz')⟩
    simpa [Nat.card_Ico] using card_le_card hl
  conv_lhs => rw [card_eq_sum_card_image (epkIndex a G)]
  simpa [Nat.mul_comm] using sum_le_sum hv

lemma epk_failed (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ eaSigma D)
    {M : ℕ} (hM : ∀ d ∈ D, d ≤ M) (haD : a ∈ D) (hdD : d ∈ D)
    (hh : a^(H+1) < 2^G) (hf : ¬ epkOk D G j) :
    G ≤ j ∧ epkNear (eaRay a d) a (2*(((2*M:ℕ):ℝ))*a) H (epkIndex a G j) := by
  unfold epkOk at hf
  push Not at hf
  obtain ⟨x,hx,hx'⟩ := hf
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have ham := hd a haD
  have hdm := hd d hdD
  have ha : 2 ≤ a := by omega
  have hex : eaTotal D x < (x:ℝ)*eaSigma D + (2:ℕ)*epkTrim G j := by
    rw [ea_total_zero hd]
    have h₁ : (eaSum D 0 x:ℝ) + 1 < (x:ℝ)+2*epkTrim G j := by exact_mod_cast hx'
    have h₂ := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (x:ℝ)-1 by exact_mod_cast (show 0 ≤ (x:ℤ)-1 by omega))
    push_cast
    linarith
  have hU : 0 < epkTrim G j := by
    have hz : (1:ℚ) ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
      rw [ea_sigma] at hs
      exact_mod_cast hs
    have := epk_zero_surplus hd hz x hp
    omega
  have hj : G ≤ j := by
    by_contra! h
    have hh' : 2^j < (2:ℕ)^G := Nat.pow_lt_pow_right (by decide) h
    exact hU.ne' (Nat.div_eq_of_lt hh')
  have hf' := ea_excess_forces hd (A:=2) (by decide) hU hM hex
  let n := epkIndex a G j
  have hn : n + H ≤ Nat.clog a x := epk_delay ha hh hj hx
  let m := Nat.clog a x - n
  have he : n+m = Nat.clog a x := by unfold m; omega
  have h₂ : epkTrim G j ≤ a^n := Nat.le_pow_clog ha _
  have hv : a^(n+m) = epNext a 0 x := by rw [he,epNext,Nat.zero_max]
  have hw : d^(Nat.clog d x) = epNext d 0 x := by rw [epNext,Nat.zero_max]
  have hu {b : ℕ} (hb : b ∈ D) : epNext b 0 x ≤ x + 2*M*a^n :=
    (hf' b hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _)
  refine ⟨hj,m,by unfold m; omega,?_⟩
  apply ea_pair_small (j:=Nat.clog d x) (A:=2*M) ha (by omega) hp
  · rw [hv]; exact ep_le_next ham _ _
  · rw [hv]; exact hu haD
  · rw [hw]; exact ep_le_next hdm _ _
  · rw [hw]; exact hu hdD
  · rw [hv]; exact ea_next_upper ha hp

end EPKFailure

section EPKDescent
open Finset Filter
open scoped Pointwise

variable {D : Finset ℕ} {w : epgWeight} {A K a : ℝ} {G : epgBlocks}

theorem epk_descent (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) : epkDescent D := by
  classical
  intro r hr G₀
  obtain ⟨a,haD,_⟩ := ep_two_bases D hd hg
  have ha := hd a haD
  have ha' : 2 ≤ a := by omega
  obtain ⟨d,hdD,hind⟩ := ea_independent hg ha'
  have hd' := hd d hdD
  let M := D.max' ⟨a,haD⟩
  have hM : ∀ d ∈ D, d ≤ M := fun _ h => le_max' _ _ h
  let C := 2*(((2*M:ℕ):ℝ))*a
  have hC : 0 ≤ C := by unfold C; positivity
  have hv := epk_escape ha' (by omega : 2 ≤ d) hC hind
  obtain ⟨H,hH,hH'⟩ := epk_few ha' hC hv (by exact Nat.mul_pos hr (by omega : 0 < a) : 1 ≤ r*a)
  let G := G₀ + a^(H+1)
  have hh : a^(H+1) < 2^G := lt_of_le_of_lt (by unfold G; omega : a^(H+1) ≤ G) Nat.lt_two_pow_self
  have hs' : 1 ≤ eaSigma D := by rw [ea_sigma]; exact_mod_cast hs
  refine ⟨G,by unfold G; omega,?_⟩
  filter_upwards [eventually_gt_atTop 0] with i hi
  let S := (range (i+1)).filter (fun j => ¬ epkOk D G j)
  let U := S.image (epkIndex a G)
  have hS (j : ℕ) (hj : j ∈ S) : G ≤ j ∧ epkNear (eaRay a d) a C H (epkIndex a G j) :=
    epk_failed hd hs' hM haD hdD hh (mem_filter.mp hj).2
  have hu : U ⊆ range (i+1) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hv : epkIndex a G j ≤ j := (Nat.clog_le_iff_le_pow ha').mpr
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_left ha' j))
    exact mem_range.mpr (by omega)
  have he : r*a*U.card ≤ i := hH' i hi U hu (by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact (hS j hj).2)
  rw [Nat.mul_assoc] at he
  have he' : r*S.card ≤ i :=
    (Nat.mul_le_mul_left r (epk_index_count ha' (fun j hj => (hS j hj).1))).trans he
  refine ⟨range (i+1) \ S,sdiff_subset,?_,fun j hj => ?_⟩
  · have hh' := card_sdiff_add_card_eq_card (show S ⊆ range (i+1) from filter_subset _ _)
    rw [card_range] at hh'
    have h₁ := congrArg (r*·) hh'
    simp only [Nat.mul_add,Nat.mul_one] at h₁
    omega
  · by_contra hn
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hn⟩)

theorem epk_rates (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) (hw : epgRegular D w A) (hk : epkFloor D w K)
    (ha : 1 < a) (hu : epkUpper D w a) (hl : epkMany D w a) :
    epgMatching D w :=
  epk_matching hd hs hw hk ha hu (epk_lower (epk_descent hd hs hg) hl)

theorem ep_suffices_continuations (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1)
    (hw : epgRegular D w A) (hk : epkFloor D w K) (hp : epgProduct D w G)
    (ha : 1 < a) (hu : epkUpper D w a) (hl : epkMany D w a)
    (h : ∀ (f : epgFunc), epgProfile w G f → ∀ i, (∃ t, 0 < f i t) → 0 < f i 0)
    (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_deconvolution hd hs hw (epk_rates hd hs hg hw hk ha hu hl) hp h k

end EPKDescent
section
variable {ι : Type*}
def epIndependentRadices (b : ι → ℕ) : Prop :=
  (∀ i, 1 < b i) ∧ ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → b i ^ m ≠ b j ^ n
end

section EPScalarAPI
open Finset
open scoped Classical

abbrev epBWord (B : Finset ℕ) (n : ↥B → ℕ) := ∀ b : ↥B, Fin (n b) → Fin b.val

def epBValue {B : Finset ℕ} (lo : ↥B → ℕ) {n : ↥B → ℕ} (z : epBWord B n) : ℕ :=
  ∑ b : ↥B, ∑ j : Fin (n b), b.val ^ (lo b + j.val) * (z b j).val

noncomputable def epBWeight {B : Finset ℕ} (p : ℕ → ℕ → ℝ)
    {n : ↥B → ℕ} (z : epBWord B n) : ℝ :=
  ∏ b : ↥B, ∏ j : Fin (n b), p b.val (z b j).val

def epBUpper (B : Finset ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i u : ℕ, i ≤ u →
  ∀ lo n : ↥B → ℕ, (∀ b : ↥B, 2^i ≤ b.val ^ lo b ∧ b.val ^ lo b < b.val * 2^i) →
  (∀ b : ↥B, 2^u ≤ b.val ^ (lo b + n b) ∧ b.val ^ (lo b + n b) < b.val * 2^u) →
  ∀ S : Finset (epBWord B n), (∀ x ∈ S, ∀ y ∈ S, epBValue lo x ≤ epBValue lo y + 2^i) →
  ∑ z ∈ S, epBWeight p z ≤ C * Real.exp ((ε-1) * ((u:ℝ)-i) * Real.log 2)

def epBAdmissible (B : Finset ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  epIndependentRadices (fun b : ↥B => b.val) ∧
  (∀ b ∈ B, ∀ z < b, 0 ≤ p b z) ∧
  (∀ b ∈ B, ∑ z ∈ range b, p b z = 1) ∧
  ∃ ζ : ℕ → ℝ, 1 ≤ ∑ b ∈ B, ζ b ∧
    ∀ b ∈ B, ∀ z < b, p b z ≤ Real.exp (-ζ b * Real.log b)

end EPScalarAPI

section EPQModel
open Finset

abbrev epqKey := ℕ × ℕ

structure epqBase where
  D : Finset ℕ
  R : ℕ → ℕ
  L : ℕ → ℕ
  min : ∀ d ∈ D, 3 ≤ d
  pos : ∀ d ∈ D, 1 ≤ L d
  radix : ∀ d ∈ D, d^(L d) = R d

variable (M : epqBase)

def epqBase.B := M.D.image M.R

def epqBase.labels (b : ℕ) : Finset epLabel :=
  (M.D.filter (fun d => M.R d = b)).biUnion fun d => {d} ×ˢ range (M.L d)

def epqBase.idx (p : epLabel) : epqKey := (M.R p.1,p.2 / M.L p.1)
def epqBase.pat (p : epLabel) : epLabel := (p.1,p.2 % M.L p.1)
def epqBase.lift (t : ℕ) (p : epLabel) : epLabel := (p.1,p.2 + M.L p.1*t)
def epqBase.block (k : epqKey) := (M.labels k.1).image (M.lift k.2)
def epqBase.keys (S : Finset epLabel) := (S.filter fun p => p.1 ∈ M.D).image M.idx
def epqBase.piece (k : epqKey) (S : Finset epLabel) := (S ∩ M.block k).image M.pat

lemma epqBase.bmin {b : ℕ} (h : b ∈ M.B) : 3 ≤ b := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  rw [← M.radix d hd]
  exact (M.min d hd).trans (Nat.le_self_pow (by have := M.pos d hd; omega) d)

lemma epqBase.mem_labels {b : ℕ} {p : epLabel} :
    p ∈ M.labels b ↔ p.1 ∈ M.D ∧ M.R p.1 = b ∧ p.2 < M.L p.1 := by
  rcases p with ⟨d,i⟩
  simp [labels,and_assoc]

lemma epqBase.idx_lift {b : ℕ} {p : epLabel} (hp : p ∈ M.labels b) (t : ℕ) :
    M.idx (M.lift t p) = (b,t) := by
  obtain ⟨hd,hb,hl⟩ := M.mem_labels.mp hp
  have hh : 0 < M.L p.1 := M.pos _ hd
  simp [idx,lift,hb,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt hl]

lemma epqBase.pat_lift {b : ℕ} {p : epLabel} (hp : p ∈ M.labels b) (t : ℕ) :
    M.pat (M.lift t p) = p := by
  have hl := (M.mem_labels.mp hp).2.2
  simp [pat,lift,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

lemma epqBase.lift_pat (p : epLabel) : M.lift (M.idx p).2 (M.pat p) = p := by
  simp [lift,idx,pat,Nat.mod_add_div]

lemma epqBase.pat_mem {p : epLabel} (hp : p.1 ∈ M.D) :
    M.pat p ∈ M.labels (M.idx p).1 :=
  M.mem_labels.mpr ⟨hp,rfl,Nat.mod_lt _ (M.pos _ hp)⟩

lemma epqBase.mem_block {p : epLabel} {k : epqKey} :
    p ∈ M.block k ↔ p.1 ∈ M.D ∧ M.idx p = k := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨(M.mem_labels.mp hp).1,M.idx_lift hp _⟩
  · rintro ⟨hp,rfl⟩
    exact mem_image.mpr ⟨M.pat p,M.pat_mem hp,M.lift_pat p⟩

lemma epqBase.keys_mem {k : epqKey} {S : Finset epLabel} :
    k ∈ M.keys S ↔ ∃ p ∈ S, p ∈ M.block k := by
  simp only [keys,mem_image,mem_filter,mem_block,and_assoc]

lemma epqBase.keys_mono : Monotone M.keys := by
  intro S T h k hk
  obtain ⟨p,hp,hp'⟩ := M.keys_mem.mp hk
  exact M.keys_mem.mpr ⟨p,h hp,hp'⟩

lemma epqBase.keys_union (S T : Finset epLabel) :
    M.keys (S ∪ T) = M.keys S ∪ M.keys T := by
  simp [keys,filter_union,image_union]

lemma epqBase.key_mem {k : epqKey} {S : Finset epLabel} (h : k ∈ M.keys S) :
    k.1 ∈ M.B := by
  obtain ⟨p,_,hp'⟩ := M.keys_mem.mp h
  obtain ⟨hd,rfl⟩ := M.mem_block.mp hp'
  exact mem_image_of_mem M.R hd

lemma epqBase.sub_piece (k : epqKey) (S : Finset epLabel) :
    M.piece k S ⊆ M.labels k.1 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨hd,rfl⟩ := M.mem_block.mp (mem_inter.mp hq).2
  exact M.pat_mem hd

lemma epqBase.mem_piece {k : epqKey} {S : Finset epLabel} {p : epLabel} :
    p ∈ M.piece k S ↔ p ∈ M.labels k.1 ∧ M.lift k.2 p ∈ S := by
  constructor
  · intro hp
    refine ⟨M.sub_piece k S hp,?_⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,rfl⟩ := M.mem_block.mp (mem_inter.mp hq).2
    rw [M.lift_pat]
    exact (mem_inter.mp hq).1
  · rintro ⟨hp,hs⟩
    exact mem_image.mpr ⟨M.lift k.2 p,mem_inter.mpr ⟨hs,mem_image_of_mem _ hp⟩,M.pat_lift hp _⟩

lemma epqBase.piece_empty {k : epqKey} {S : Finset epLabel} (h : k ∉ M.keys S) :
    M.piece k S = ∅ := by
  ext p
  simp only [M.mem_piece,notMem_empty,iff_false]
  exact fun hp => h (M.keys_mem.mpr ⟨_,hp.2,mem_image_of_mem _ hp.1⟩)

lemma epqBase.piece_union (k : epqKey) (S T : Finset epLabel) :
    M.piece k (S ∪ T) = M.piece k S ∪ M.piece k T := by
  ext p
  simp only [mem_union,M.mem_piece]
  tauto

lemma epqBase.piece_sdiff (k : epqKey) (S T : Finset epLabel) :
    M.piece k (S \ T) = M.piece k S \ M.piece k T := by
  ext p
  simp only [mem_sdiff,M.mem_piece]
  tauto

lemma epqBase.piece_full {k : epqKey} {S : Finset epLabel} (h : M.block k ⊆ S) :
    M.piece k S = M.labels k.1 := by
  apply Subset.antisymm (M.sub_piece k S)
  intro p hp
  exact M.mem_piece.mpr ⟨hp,h (mem_image_of_mem _ hp)⟩

end EPQModel
