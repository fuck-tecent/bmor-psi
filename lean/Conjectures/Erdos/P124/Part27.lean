import Conjectures.Erdos.P124.Part26
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evQuiet_approx (hb : 2 ≤ b) (hu : w ≤ R)
    (he : ∀ i, t+w ≤ epfTime b i → epfTime b i < t+R → epfDigit b i x = 0) :
    ∃ z : ℤ, (2:ℝ)^(t+R) * |epfQ b (t+w)*x-z| ≤ epfQ b (t+w) := by
  obtain ⟨z,hz⟩ := epfDigit_approx (x:=x) (y:=0) hb
    (Nat.add_le_add_left hu t)
    (fun i hi hi' => (he i hi hi').trans (evDigit_zero b i).symm)
  exact ⟨z,by simpa using hz⟩

lemma evQuiet_near {z : ℤ} (hq : 0 < q) (hk : k+3 ≤ R) (hx : evShell t x)
    (he : (2:ℝ)^(t+R)*|q*x-z| ≤ q) :
    0 < z.natAbs ∧ z.natAbs < q ∧
    (2:ℝ)^(k+2) * |q*|x| - (z.natAbs:ℝ)| ≤ q*|x| := by
  have hh : (2:ℝ)^(k+2) * |q*|x| - (z.natAbs:ℝ)| ≤ q*|x| := by
    have hh1 : |q*|x| - (z.natAbs:ℝ)| ≤ |q*x-z| := by
      simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs] using
        abs_abs_sub_abs_le_abs_sub (q*x) (z:ℝ)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(t+1) by positivity)
    rw [←mul_assoc,←pow_add]
    apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : t+1+(k+2) ≤ t+R)) hh1 (abs_nonneg _) (by positivity)).trans
    apply he.trans
    linarith only [mul_le_mul_of_nonneg_left hx.2.2.le (Nat.cast_nonneg (α:=ℝ) q)]
  have hh' := epfNear_half hh
  have h1 := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α:=ℝ) q)
  have hp := mul_pos (show (0:ℝ) < q by positivity) hx.pos
  have h2 : (0:ℝ) < z.natAbs := by
    linarith only [hh',hp,le_abs_self (q*|x| - (z.natAbs:ℝ))]
  have h3 : (z.natAbs:ℝ) < q := by
    linarith only [hh',hp,h1,neg_le_abs (q*|x| - (z.natAbs:ℝ))]
  exact ⟨by exact_mod_cast h2,by exact_mod_cast h3,hh⟩

lemma evQuiet_bound (hb : 2 ≤ b) (hb' : 2*b ≤ 2^D) (hx : evShell t x)
    (he : (2:ℝ)^(k+2) * |epfQ b (t+w)*|x| - (n:ℝ)| ≤ epfQ b (t+w)*|x|) :
    n ≤ 2^(w+D) := by
  let q := epfQ b (t+w)
  have h1 := epfNear_half he
  have h2 : (n:ℝ) ≤ 2*q*|x| := by
    unfold q
    linarith only [h1,neg_le_abs (epfQ b (t+w)*|x| - (n:ℝ)),
      show (0:ℝ) ≤ (epfQ b (t+w):ℝ)*|x| by positivity]
  have h3 := epfQ_lt_real hb (t+w)
  rw [pow_add] at h3
  have h4 : 2*(b:ℝ) ≤ 2^D := by exact_mod_cast hb'
  have h5 : 2*q*|x| ≤ (2:ℝ)^(w+D) := by
    unfold q
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right h3.le (abs_nonneg x),
      mul_le_mul_of_nonneg_left hx.upper (show 0 ≤ (b:ℝ)*2^w by positivity),
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ (2:ℝ)^w by positivity)]
  exact_mod_cast h2.trans h5

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def evIndependent (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j

def evRatioBound (a b E : ℕ) : Prop :=
  ∀ i j H h p q : ℕ, 1 ≤ H → 1 ≤ h → i ≤ 2^h → j ≤ 2^h →
      0 < p → p ≤ 2^H → 0 < q → q ≤ 2^H → p*a^i ≠ q*b^j →
      q*b^j ≤ 2^(E*H*h^3) * Nat.dist (p*a^i) (q*b^j)

lemma evRatioBound_mono (he : E ≤ C) (h : evRatioBound a b E) :
    evRatioBound a b C := by
  intro i j H h' p q hH hh hi hj hp hp' hq hq' hn
  apply (h i j H h' p q hH hh hi hj hp hp' hq hq' hn).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)))

lemma evRatioBound_all (hr : ∀ b ∈ B, 2 ≤ b) (hi : evIndependent B) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → evRatioBound a b E := by
  have hh (a b : B) : ∀ᶠ E : ℕ in atTop, a.val ≠ b.val → evRatioBound a b E := by
    by_cases h : a.val = b.val
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    obtain ⟨E,_,he⟩ := evGapNe (hr _ a.property) (hr _ b.property)
      (hi _ a.property _ b.property h)
    filter_upwards [eventually_ge_atTop E] with _ hE _
    exact evRatioBound_mono hE he
  obtain ⟨E,hE,he⟩ := ((eventually_ge_atTop 1).and
    (eventually_all.mpr fun a => eventually_all.mpr (hh a))).exists
  exact ⟨E,hE,fun a ha b hb => he ⟨a,ha⟩ ⟨b,hb⟩⟩

lemma evQuiet_impossible (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1)
    (hE : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → evRatioBound a b E)
    {X : ℕ → ℕ} (ht : t ≤ 2^h) (hh : 1 ≤ h) (hH : 1 ≤ H)
    (hx : ∀ b ∈ B, 0 < X b ∧ X b < epfQ b t ∧ X b ≤ 2^H ∧
      (2:ℝ)^(k+2)*|epfQ b t*x-X b| ≤ epfQ b t*x)
    (hk : E*H*h^3+2 ≤ k) : False := by
  obtain ⟨a,ha,b,hb,hne,he⟩ := evCross_exists (X:=X) (t:=t) hg
    (fun b hb => ⟨(hx b hb).1,(hx b hb).2.1⟩)
  obtain ⟨hxa,_,hxa',h1⟩ := hx a ha
  obtain ⟨hxb,_,hxb',h2⟩ := hx b hb
  have ht' : X a*epfQ b t ≤ 2^(E*H*h^3)*Nat.dist (X b*epfQ a t) (X a*epfQ b t) :=
    hE a ha b hb hne _ _ H h _ _ hH hh ((epfQIdx_le (hr _ ha) _).trans ht)
      ((epfQIdx_le (hr _ hb) _).trans ht) hxb hxb' hxa hxa' he
  have he' := epfNear_ratio h1 h2
  rw [mul_comm (epfQ a t),mul_comm (epfQ b t)] at he'
  exact epfPair_end (Nat.mul_pos hxa (epfQ_pos (hr _ hb) _))
    (he'.trans (Nat.le_add_right _ _)) ht' hk

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evIgnite_aux (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1)
    (hE : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → evRatioBound a b E)
    (hD : ∀ b ∈ B, 2*b ≤ 2^D)
    (ht : t+w ≤ 2^h) (hh : 1 ≤ h) (hw : 1 ≤ w) (hR : w ≤ R)
    (hx : evShell t x) (hk : E*(w+D)*h^3+5 ≤ R) :
    ∃ i : ℕ, t+w ≤ i ∧ i < t+R ∧ epfFires B x i := by
  by_contra! h
  have he (b) (hb : b ∈ B) :
      ∃ z : ℕ, 0 < z ∧ z < epfQ b (t+w) ∧ z ≤ 2^(w+D) ∧
        (2:ℝ)^(R-3+2) * |epfQ b (t+w)*|x| - z| ≤ epfQ b (t+w)*|x| := by
    obtain ⟨z,hz⟩ := evQuiet_approx (x:=x) (t:=t) (hr b hb) hR (fun j hj hj' =>
      by_contra fun hn => h _ hj hj' ⟨b,hb,j,rfl,hn⟩)
    obtain ⟨hz₁,hz₂,hz₃⟩ := evQuiet_near (k:=R-3) (epfQ_pos (hr b hb) _) (by omega) hx hz
    exact ⟨z.natAbs,hz₁,hz₂,evQuiet_bound (hr b hb) (hD b hb) hx hz₃,hz₃⟩
  choose! X hX using he
  exact evQuiet_impossible hr hg hE ht hh (by omega : 1 ≤ w+D) hX (by omega)

lemma evIgnite_coeff (hh : 1 ≤ h) (hw : 1 ≤ w) :
    E*(w+D)*h^3+5 ≤ (E*(1+D)+5)*w*h^3 := by
  have hw' : w + D ≤ (1+D)*w := by nlinarith
  calc E*(w+D)*h^3+5
      _ ≤ E*((1+D)*w)*h^3+5*(w*h^3) := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw'))
        (by simpa using Nat.mul_le_mul_left 5 (show 0 < w*h^3 by positivity))
      _ = (E*(1+D)+5)*w*h^3 := by ring

lemma evIgnite_events (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1)
    (hi : evIndependent B) :
    ∃ A : ℕ, ∀ t w R h : ℕ, t+w ≤ 2^h → 1 ≤ h → 1 ≤ w → w ≤ R →
      ∀ x : ℝ, evShell t x → A*w*h^3 ≤ R →
      ∃ i : ℕ, t+w ≤ i ∧ i < t+R ∧ epfFires B x i := by
  obtain ⟨E,_,hE⟩ := evRatioBound_all hr hi
  let D := 2*B.sup id
  have hD (b) (hb : b ∈ B) : 2*b ≤ 2^D :=
    (Nat.mul_le_mul_left _ (Finset.le_sup (f:=id) hb)).trans (show D < 2^D from Nat.lt_two_pow_self).le
  exact ⟨E*(1+D)+5,fun t w R h ht hh hw hR x hx hk =>
    evIgnite_aux hr hg hE hD ht hh hw hR hx ((evIgnite_coeff hh hw).trans hk)⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evIgnite_length (A h : ℕ) :
    A*h^3 ≤ 2^((A+3)*(Nat.log 2 h+1)) := by
  let L := Nat.log 2 h+1
  have hh : h ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  have hA : A ≤ 2^(A*L) := (show A < 2^A from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold L; nlinarith))
  have he := Nat.mul_le_mul hA (Nat.pow_le_pow_left hh 3)
  rw [←pow_mul,←pow_add,show A*L+L*3 = (A+3)*L by ring] at he
  exact he

lemma evIgnite_width (hL : 10*(L*K) ≤ n) (hW : 2^n ≤ W^10) :
    2^(L*K) ≤ W := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
  rw [←pow_mul,mul_comm (L*K)]
  exact (Nat.pow_le_pow_right (by decide) hL).trans hW

lemma evIgnite_count (ha : a ≤ t) (ht : t < a+2*W) (hw : 2^(L*K) ≤ W)
    (he : ∀ i < K, ∃ j : ℕ, t+2^(L*i) ≤ j ∧ j < t+2^(L*(i+1)) ∧ epfFires B x j) :
    K ≤ (epfSupport B a (a+6*W) x).card := by
  choose! f hf using he
  have hu (i j : ℕ) (hi : i < K) (hj : j ≤ K) (hij : i < j) : f i < t+2^(L*j) :=
    (hf i hi).2.1.trans_le (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hij)) _)
  have he' (i j) (hi : i < K) (hj : j < K) (hij : i < j) : f i < f j :=
    (hu i j hi hj.le hij).trans_le (hf j hj).1
  rw [←card_range K]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have him := mem_range.mp hi
    have ht' := hu i K him le_rfl him
    have hi' := (hf i him).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ha.trans ((Nat.le_add_right _ _).trans hi'),show f i < a+6*W by omega⟩,(hf i him).2.2⟩
  intro i hi j hj hh
  rcases Nat.lt_trichotomy i j with hl|he|hg
  · exact False.elim ((he' i j (mem_range.mp hi) (mem_range.mp hj) hl).ne hh)
  · exact he
  exact False.elim ((he' j i (mem_range.mp hj) (mem_range.mp hi) hg).ne hh.symm)

lemma evIgnition (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1)
    (hi : evIndependent B) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n a W K : ℕ, a ≤ 2^n → W ≤ 2^n → 2^n ≤ W^10 →
      C*K*(Nat.log 2 (n+2)+1) ≤ n → epfIgnition B a (a+2*W) (a+6*W) K := by
  obtain ⟨A,hA⟩ := evIgnite_events hr hg hi
  refine ⟨10*(A+3),by omega,?_⟩
  intro n a W K ha hW hw hK x hx hx₁ hx₂
  obtain ⟨t,hat,ht,hx⟩ := evShell_of hx hx₁ hx₂
  let L := (A+3)*(Nat.log 2 (n+2)+1)
  have hk : 10*(L*K) ≤ n := by
    convert hK using 1
    unfold L
    ring
  have hW' := evIgnite_width hk hw
  apply evIgnite_count hat ht hW'
  intro i hi'
  let w := 2^(L*i)
  let R := 2^(L*(i+1))
  have hw' : w ≤ R := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_succ i))
  have hR : R ≤ W := (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hi')).trans hW'
  apply hA t w R (n+2) _ (by omega) (by unfold w; exact Nat.two_pow_pos _) hw' x hx
  · unfold R w
    rw [Nat.mul_add,mul_one,pow_add]
    simpa only [L,mul_assoc,mul_left_comm,mul_comm] using
      Nat.mul_le_mul_left (2^(L*i)) (evIgnite_length A (n+2))
  rw [pow_add]
  norm_num
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evPair_bound (hb : 2 ≤ b) (hp : epfPairGap a b) (D : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ i j n k : ℕ, 0 < i+j → i ≤ 2^n+D → j ≤ 2^n+D →
      2^k * Nat.dist (a^i) (b^j) ≤ a^i+b^j → k ≤ C*(n+1) := by
  obtain ⟨E,hE⟩ := hp
  refine ⟨(2*D+4)*E+2,by omega,?_⟩
  intro i j n k hij hi hj he
  have hh : 2+i+j ≤ 2^((2*D+4)*(n+1)) := by
    have hh₀ : 2+i+j ≤ 2^n*(2*D+4) := by
      nlinarith only [hi,hj,Nat.two_pow_pos n,Nat.zero_le D]
    have hh₁ := hh₀.trans (Nat.mul_le_mul_left _
      (show 2*D+4 ≤ 2^(2*D+4) from Nat.lt_two_pow_self.le))
    rw [←pow_add] at hh₁
    exact hh₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hg := (hE i j hij).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh E))
  rw [←pow_mul] at hg
  by_contra! h
  exact epfPair_end (by positivity) he hg (by nlinarith)

lemma evPair_short (ha : 2 ≤ a) (hu : 2^u ≤ C*a^i) (hv : a^j ≤ C*2^v)
    (ht : 2^v ≤ C*a^j) (hw : a^i ≤ C*2^u) (h : 2*C < v-u) :
    i < j ∧ j-i ≤ v-u+2*C := by
  have hC : C ≤ 2^C := Nat.lt_two_pow_self.le
  have h₀ : 0 < C := by
    by_contra! hc
    rw [show C=0 by omega,zero_mul] at hu
    exact (Nat.two_pow_pos _).not_ge hu
  have h₁ : i < j := by
    by_contra! h'
    have hh := ht.trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_right
      (show 0 < a by omega) h')).trans (Nat.mul_le_mul_left C hw))
    have hh' := hh.trans (Nat.mul_le_mul hC (Nat.mul_le_mul_right _ hC))
    rw [←pow_add,←pow_add] at hh'
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh'
    omega
  have h₂ : 2^u*2^(j-i) ≤ 2^C*(2^C*2^v) := by
    apply (Nat.mul_le_mul hu (Nat.pow_le_pow_left ha (j-i))).trans
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le h₁.le]
    exact Nat.mul_le_mul hC (hv.trans (Nat.mul_le_mul_right _ hC))
  rw [←pow_add,←pow_add,←pow_add] at h₂
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂
  exact ⟨h₁,by omega⟩

lemma evPair_cross {P Q x y A D : ℕ} (hP : 0 < P) (hx : 0 < x) (hy : 0 < y)
    (h1 : C * Nat.dist (P*y) (Q*x) ≤ P*y)
    (h2 : C * Nat.dist (P*A*y) (Q*D*x) ≤ P*A*y) :
    C * Nat.dist A D ≤ A + D := by
  have hh := epfPair_cross hP h1 h2
  rw [Nat.dist_mul_left,←mul_add,mul_left_comm C] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos hx hy)

lemma evPair_long (ha : 2 ≤ a) (h : a^i ≤ C*2^t) :
    i ≤ t+2*C := by
  have hh := ((Nat.pow_le_pow_left ha i).trans h).trans (Nat.mul_le_mul_right _
    (show C ≤ 2^C from Nat.lt_two_pow_self.le))
  rw [←pow_add] at hh
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

lemma evSpacings (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : epfPairGap a b) :
    epvSpacings a b := by
  intro C
  obtain ⟨E,hE,hp⟩ := evPair_bound hb hp (2*C)
  have he (i j t k : ℕ) (hij : 0 < i+j) (hi : i ≤ t+2*C) (hj : j ≤ t+2*C)
      (h : 2^k * Nat.dist (a^i) (b^j) ≤ a^i+b^j) :
      k ≤ (2*E+2*C)*(Nat.log 2 (t+2)+1) := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t+2)
    apply (hp i j (Nat.log 2 (t+2)+1) k hij (by omega) (by omega) h).trans
    nlinarith
  refine ⟨2*E+2*C,by omega,?_,?_⟩
  · intro t h ht
    obtain ⟨i,j,hi,_,_,hi',_,hj',hs⟩ := ht
    exact he i j _ _ (by omega) (evPair_long ha hi') (evPair_long hb hj') (by omega)
  intro t u h ht hu htu
  obtain ⟨i,j,_,_,hi,hi',hj,hj',hs⟩ := ht
  obtain ⟨p,q,_,_,hp,hp',hq,hq',hr⟩ := hu
  obtain ⟨hip,hip'⟩ := evPair_short ha hi hp' hp hi' (by omega)
  obtain ⟨hjq,hjq'⟩ := evPair_short hb hj hq' hq hj' (by omega)
  apply he (p-i) (q-j) _ _ (by omega) hip' hjq'
  have hu₁ : 2^h * Nat.dist (b^j*1) (a^i*1) ≤ b^j*1 := by
    rw [mul_one,mul_one,Nat.dist_comm]
    exact hs
  have hu₂ : 2^h * Nat.dist (b^j*b^(q-j)*1) (a^i*a^(p-i)*1) ≤ b^j*b^(q-j)*1 := by
    rw [mul_one,mul_one,←pow_add,←pow_add,Nat.add_sub_of_le hjq.le,
      Nat.add_sub_of_le hip.le,Nat.dist_comm]
    exact hr
  rw [Nat.dist_comm,add_comm]
  exact evPair_cross (by positivity) (by decide) (by decide) hu₁ hu₂

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def evGlyphs (b n : ℕ) : Finset (ℕ × ℤ) :=
  range n ×ˢ Icc (-(b:ℤ)-1) (b+1)

def evWords (b n k : ℕ) : Finset (Finset (ℕ × ℤ)) :=
  (evGlyphs b (n+1)).powerset.filter (fun S => S.card ≤ k)

def evEval (b : ℕ) (g : ℕ × ℤ) := (b:ℤ)^g.1*g.2

def evRead (b : ℕ) (S : Finset (ℕ × ℤ)) : ℕ := (∑ g ∈ S, evEval b g).natAbs

lemma evGlyphs_mono (b : ℕ) (h : n ≤ m) : evGlyphs b n ⊆ evGlyphs b m :=
  product_subset_product (range_mono h) Subset.rfl

lemma evGlyphs_next {S : Finset (ℕ × ℤ)} (h : S ⊆ evGlyphs b n) (z : ℤ) :
    (n,z) ∉ S := by
  intro hn
  exact Nat.lt_irrefl n (mem_range.mp (mem_product.mp (h hn)).1)

lemma evWords_approx (hb : 2 ≤ b) (j n : ℕ) (x : ℝ) :
    ∃ S : Finset (ℕ × ℤ), S ⊆ evGlyphs b n ∧
      S.card ≤ ((Ico j (j+n)).filter (fun i => epfDigit b i x ≠ 0)).card ∧
      epfRound ((b:ℝ)^(j+n)*x) =
        (b:ℤ)^n * epfRound ((b:ℝ)^j*x) + ∑ g ∈ S, evEval b g := by
  induction n generalizing j with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hc,he⟩ := ih (j+1)
    have h₀ : j+(n+1) = j+1+n := by omega
    rw [h₀,←insert_Ico_add_one_left_eq_Ico (by omega : j < j+1+n),filter_insert]
    have h₁ : epfRound ((b:ℝ)^(j+1)*x) =
        epfDigit b j x + (b:ℤ) * epfRound ((b:ℝ)^j*x) := by
      rw [epfDigit,sub_add_cancel]
    rw [h₁] at he
    have hu := hS.trans (evGlyphs_mono b (Nat.le_succ n))
    by_cases hz : epfDigit b j x = 0
    · refine ⟨S,hu,by simpa only [hz,ne_eq,not_true_eq_false,ite_false] using hc,?_⟩
      rw [hz,zero_add] at he
      rw [he,pow_succ,mul_assoc]
    have hn : (n,epfDigit b j x) ∈ evGlyphs b (n+1) := by
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),mem_Icc.mpr ?_⟩
      have hh := abs_le.mp (epfDigit_bound hb j x)
      omega
    refine ⟨insert (n,epfDigit b j x) S,insert_subset hn hu,?_,?_⟩
    · rw [ite_eq_left hz,card_insert_of_notMem (evGlyphs_next hS _),
        card_insert_of_notMem (by simp)]
      exact Nat.add_le_add_right hc _
    rw [he,sum_insert (evGlyphs_next hS _),evEval,pow_succ]
    dsimp
    ring

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

noncomputable def evFinal (b v : ℕ) (x : ℝ) :=
  (epfRound (epfQ b v*x)).natAbs

lemma evFinal_near (hb : 2 ≤ b) (hx : evShell t x) (hk : k+3 ≤ R) :
    0 < evFinal b (t+R) x ∧
    (2:ℝ)^(k+2) * |epfQ b (t+R)*|x| - evFinal b (t+R) x| ≤ epfQ b (t+R)*|x| := by
  have he : (2:ℝ)^(t+R) * |epfQ b (t+R)*x-epfRound (epfQ b (t+R)*x)| ≤ epfQ b (t+R) :=
    (mul_le_of_le_one_right (by positivity) ((epfRound_err _).trans
      (by norm_num))).trans (epfQ_ge_real hb _)
  have hh := evQuiet_near (epfQ_pos hb _) hk hx he
  exact ⟨hh.1,hh.2.2⟩

lemma evInitial_bound (hb : 2 ≤ b) (hx : evShell t x) :
    |epfRound (epfQ b t*x)| ≤ (b:ℤ)+1 := by
  have hh : |(epfRound (epfQ b t*x):ℝ)| ≤ (b:ℝ)+1 := by
    have hu : |(epfQ b t:ℝ)*x| ≤ b := by
      rw [abs_mul,Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_right (epfQ_lt_real hb t).le hx.pos.le).trans
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hx.upper
    have he := abs_add_le ((epfQ b t:ℝ)*x) (epfRound (epfQ b t*x)-(epfQ b t:ℝ)*x)
    rw [add_sub_cancel,abs_sub_comm] at he
    linarith only [hu,he,epfRound_err (epfQ b t*x)]
  exact_mod_cast hh

lemma evEncode_card (hb : 2 ≤ b) (hb' : b ∈ B) (ha : a ≤ t) (hv : t+R ≤ v) :
    ((Ico (epfQIdx b t) (epfQIdx b (t+R))).filter (fun i => epfDigit b i x ≠ 0)).card ≤
    (epfSupport B a v x).card := by
  apply card_le_card_of_injOn (epfTime b)
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ha.trans ((epfQIdx_le_time hb).mp hl),
      ((epfTime_lt_QIdx hb).mp hu).trans_le hv⟩,b,hb',j,rfl,hj'⟩
  exact (epfTime_strict hb).injective.injOn

lemma evEncode (hb : 2 ≤ b) (hb' : b ∈ B) (ha : a ≤ t) (hv : t+R ≤ v)
    (hx : evShell t x) (hs : (epfSupport B a v x).card < K) :
    ∃ S ∈ evWords b R K, evRead b S = evFinal b (t+R) x := by
  let j := epfQIdx b t
  let n := epfQIdx b (t+R)-j
  let z := epfRound (epfQ b t*x)
  have hn : n ≤ R := by
    simpa [n,j] using epfQIdx_diff_upper hb (Nat.le_add_right t R)
  have he : j+n = epfQIdx b (t+R) :=
    Nat.add_sub_of_le (epfQIdx_mono _ (Nat.le_add_right _ _))
  obtain ⟨S,hS,hc,hr⟩ := evWords_approx hb j n x
  rw [he] at hc hr
  have hz : (n,z) ∈ evGlyphs b (R+1) := by
    refine mem_product.mpr ⟨mem_range.mpr (by simpa using hn),mem_Icc.mpr ?_⟩
    have hu : |z| ≤ (b:ℤ)+1 := evInitial_bound hb hx
    have hh := abs_le.mp hu
    omega
  have hs' := hc.trans_lt ((evEncode_card hb hb' ha hv).trans_lt hs)
  refine ⟨insert (n,z) S,mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz
    (hS.trans (evGlyphs_mono b (by omega)))),?_⟩,?_⟩
  · rw [card_insert_of_notMem (evGlyphs_next hS _)]
    exact hs'
  rw [evRead,sum_insert (evGlyphs_next hS _),evFinal,epfQ_real b (t+R),hr]
  unfold z
  rw [epfQ_real b t]
  rfl

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evFinal_same (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : evShell t x) (hy : evShell u y)
    (hu : t ≤ u) (hk : k+3 ≤ R)
    (h1 : evFinal a (t+R) x = evFinal a (u+R) y)
    (h2 : evFinal b (t+R) x = evFinal b (u+R) y) :
    let i := epfQIdx a (u+R)-epfQIdx a (t+R)
    let j := epfQIdx b (u+R)-epfQIdx b (t+R)
    2^k * Nat.dist (a^i) (b^j) ≤ a^i+b^j := by
  obtain ⟨hxa,h1'⟩ := evFinal_near ha hx hk
  obtain ⟨hxb,h2'⟩ := evFinal_near hb hx hk
  have e1 := epfNear_ratio h1' h2'
  have e2 := epfNear_ratio (evFinal_near ha hy hk).2 (evFinal_near hb hy hk).2
  rw [←h1,←h2,epfQ_ratio a (Nat.add_le_add_right hu R),
    epfQ_ratio b (Nat.add_le_add_right hu R)] at e2
  exact evPair_cross (epfQ_pos ha _) hxa hxb e1 e2

lemma evFinal_lag (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : epfPairGap a b) :
    ∃ D : ℕ, 1 ≤ D ∧ a ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ∀ t u : ℕ, u-t ≤ 2^(n+2) →
    ∀ x y, evShell t x → evShell u y →
      evFinal a (t+D*n) x = evFinal a (u+D*n) y →
      evFinal b (t+D*n) x = evFinal b (u+D*n) y → u-t ≤ a := by
  obtain ⟨E,hE,hp⟩ := evPair_bound hb hp 0
  let D := 4*E+4+a
  refine ⟨D,by unfold D; omega,by unfold D; omega,?_⟩
  intro n hn t u htu x y hx hy he hf
  by_contra! h
  have ht := Nat.add_le_add_right (show t ≤ u by omega) (D*n)
  have he' : E*(n+2+1)+4 ≤ D*n := by
    unfold D
    nlinarith
  have hu := evFinal_same ha hb hx hy (by omega) (by omega : D*n-3+3 ≤ D*n) he hf
  have h₁ := epfQIdx_diff_lower ha ht
  have h₂ := epfQIdx_diff_upper ha ht
  have h₃ := epfQIdx_diff_upper hb ht
  have h₀ : 0 < epfQIdx a (u+D*n)-epfQIdx a (t+D*n) := by
    by_contra! hz
    rw [show epfQIdx a (u+D*n)-epfQIdx a (t+D*n) = 0 by omega,zero_add,mul_one] at h₁
    omega
  have hh := hp _ _ (n+2) _ (Nat.add_pos_left h₀ _) (by omega) (by omega) hu
  omega

lemma evSeparated_count {S : Finset ℕ} (hW : 1 ≤ W) (hs : epvSeparated W S)
    (hd : ∀ a ∈ S, ∀ b ∈ S, 2*(b-a) < K*W) : S.card ≤ K := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := S.min' h
  have ha : a ∈ S := S.min'_mem h
  let f (b : ℕ) := 2*(b-a)/W
  have hlt (b c : ℕ) (hb : b ∈ S) (hc : c ∈ S) (he : b < c) : f b < f c := by
    have hu : a ≤ b := S.min'_le _ hb
    have hh := hs b hb c hc he
    unfold f
    rw [Nat.lt_iff_add_one_le,← Nat.add_div_right _ hW]
    exact Nat.div_le_div_right (by omega)
  rw [←card_range K]
  apply Finset.card_le_card_of_injOn f
  · intro b hb
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (hd a ha b hb))
  intro b hb c hc he
  rcases Nat.lt_trichotomy b c with hl|hl|hl
  · exact False.elim ((hlt b c hb hc hl).ne he)
  · exact hl
  exact False.elim ((hlt c b hc hb hl).ne he.symm)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evMiss_word (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ∈ B) (hb' : b ∈ B)
    (hR : R ≤ W) (hm : epvMiss B u W K) :
    ∃ t : ℕ, ∃ x : ℝ, ∃ g ∈ evWords a R K ×ˢ evWords b R K,
      u ≤ t ∧ t < u+2*W ∧ evShell t x ∧ evRead a g.1 = evFinal a (t+R) x ∧
        evRead b g.2 = evFinal b (t+R) x := by
  unfold epvMiss epfIgnition at hm
  push Not at hm
  obtain ⟨x,hx,hx',hx'',hs⟩ := hm
  obtain ⟨t,hu,ht,hx⟩ := evShell_of hx hx' hx''
  obtain ⟨S,hS,hS'⟩ := evEncode ha ha' hu (by omega : t+R ≤ u+6*W) hx hs
  obtain ⟨T,hT,hT'⟩ := evEncode hb hb' hu (by omega : t+R ≤ u+6*W) hx hs
  exact ⟨t,x,(S,T),mem_product.mpr ⟨hS,hT⟩,hu,ht,hx,hS',hT'⟩

lemma evTiming_raw (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ∈ B) (hb' : b ∈ B)
    (hp : epfPairGap a b) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ n W K : ℕ, 1 ≤ n → D*n ≤ W → W ≤ 2^n →
    ∀ S : Finset ℕ, epvSeparated W S → epvWindow (2^n) S → (∀ u ∈ S, epvMiss B u W K) →
      S.card ≤ 7 * ((evWords a (D*n) K).card * (evWords b (D*n) K).card) := by
  obtain ⟨D,hD,hD',hd⟩ := evFinal_lag ha hb hp
  refine ⟨D,hD,?_⟩
  intro n W K hn hW hW' S hs hw hm
  have haW : a ≤ W := by nlinarith
  choose! t x g hg using fun u hu => evMiss_word ha hb ha' hb' hW (hm u hu)
  rw [←card_product]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=g) (fun u hu => (hg u hu).1)
  intro z _
  apply evSeparated_count (by omega : 1 ≤ W)
  · intro u hu v hv
    exact hs u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
  intro u hu v hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨_,hu₁,hu₂,hu₃,hu₄,hu₅⟩ := hg u hu
  obtain ⟨_,hv₁,hv₂,hv₃,hv₄,hv₅⟩ := hg v hv
  rw [hu'] at hu₄ hu₅
  rw [hv'] at hv₄ hv₅
  have htu : t v - t u ≤ 2^(n+2) := by
    have := hw u hu v hv
    rw [pow_add]
    norm_num
    omega
  have := hd n hn (t u) (t v) htu (x u) (x v) hu₃ hv₃ (hu₄.symm.trans hv₄) (hu₅.symm.trans hv₅)
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evSmall_subsets {ι : Type*} (S : Finset ι) (K M L : ℕ) (hM : 1 ≤ M)
    (hS : S.card ≤ L*M) :
    (S.powerset.filter (fun T => T.card ≤ K)).card ≤ 2^(2*L)*M^K := by
  let T := S.powerset.filter (fun T => T.card ≤ K)
  let z := (M:ℝ)⁻¹
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := inv_le_one_of_one_le₀ hm
  have hh : (T.card:ℝ)*z^K ≤ Real.exp L := by
    calc (T.card:ℝ)*z^K
      _ = ∑ _ ∈ T, z^K := by simp
      _ ≤ ∑ t ∈ T, z^t.card := Finset.sum_le_sum (fun t ht =>
        pow_le_pow_of_le_one hz.le hz' (mem_filter.mp ht).2)
      _ ≤ ∑ t ∈ S.powerset, z^t.card := Finset.sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∏ _ ∈ S, (1+z) := by
        simpa only [prod_const] using (Finset.prod_one_add (f:=fun _ => z) S).symm
      _ ≤ Real.exp (∑ _ ∈ S, z) := Real.prod_one_add_le_exp_sum _ (fun _ => hz.le)
      _ ≤ Real.exp L := by
        apply Real.exp_le_exp.mpr
        rw [sum_const,nsmul_eq_mul]
        unfold z
        rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
        exact_mod_cast hS
  have he : Real.exp L ≤ (2:ℝ)^(2*L) := by
    rw [pow_mul,←one_mul (L:ℝ),mul_comm (1:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have ht := hh.trans he
  unfold z at ht
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at ht
  exact_mod_cast ht

lemma evGlyphs_card (b n : ℕ) :
    (evGlyphs b n).card = n*(2*b+3) := by
  rw [evGlyphs,card_product,card_range,Int.card_Icc]
  congr 1
  omega

lemma evWords_count (hM : 1 ≤ m) (hS : (n+1)*(2*b+3) ≤ L*m) :
    (evWords b n K).card ≤ 2^(2*L)*m^K :=
  evSmall_subsets _ _ _ _ hM (by rw [evGlyphs_card]; exact hS)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evTiming_bound (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ∈ B) (hb' : b ∈ B)
    (hp : epfPairGap a b) :
    ∃ D A : ℕ, 1 ≤ D ∧ 1 ≤ A ∧ ∀ n W K : ℕ, 1 ≤ n → D*n ≤ W → W ≤ 2^n →
    ∀ S : Finset ℕ, epvSeparated W S → epvWindow (2^n) S → (∀ u ∈ S, epvMiss B u W K) →
    ∀ L m : ℕ, 1 ≤ m → A*n ≤ L*m → S.card ≤ 2^(4*L+3)*m^(2*K) := by
  obtain ⟨D,hD,hd⟩ := evTiming_raw ha hb ha' hb' hp
  let A := (D+1)*(2*(a+b)+3)
  refine ⟨D,A,hD,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),?_⟩
  intro n W K hn hW hW' S hs hw hm L m h₁ h₂
  have he (r : ℕ) (hr : r ≤ a+b) :
      (evWords r (D*n) K).card ≤ 2^(2*L)*m^K := by
    apply evWords_count h₁
    apply le_trans _ h₂
    unfold A
    rw [mul_right_comm (D+1)]
    exact Nat.mul_le_mul (by nlinarith) (by omega)
  apply (hd n W K hn hW hW' S hs hw hm).trans
  apply (Nat.mul_le_mul (show 7 ≤ 2^3 by decide)
    (Nat.mul_le_mul (he a (by omega)) (he b (by omega)))).trans
  rw [show 4*L+3 = 3+(2*L+2*L) by omega,pow_add,pow_add,show 2*K=K+K by omega,pow_add]
  exact le_of_eq (by ring)

lemma evTiming_dense {A : ℕ} (_hA : 1 ≤ A) (hn : 200 ≤ n)
    (hk : 200*(200*A)*K ≤ n)
    (h : r ≤ 2^(4*(n/100)+3)*(200*A)^(2*K)) : r ≤ 2^(n/10) := by
  have he := Nat.pow_le_pow_left (show 200*A ≤ 2^(200*A) from Nat.lt_two_pow_self.le) (2*K)
  have he' := h.trans (Nat.mul_le_mul_left _ he)
  rw [←pow_mul,←pow_add] at he'
  apply he'.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [show 200*A*(2*K) = 2*(200*A*K) by ring]
  rw [show 200*(200*A)*K = 200*(200*A*K) by ring] at hk
  omega

lemma evTiming_sparse {A : ℕ} (hA : 4*A+3 ≤ C) (hn : 1 ≤ n)
    (h : r ≤ 2^(4*A+3)*(n+1)^(2*K)) : r ≤ (n+1)^(C*(K+1)) := by
  have he := Nat.mul_le_mul_right ((n+1)^(2*K))
    (Nat.pow_le_pow_left (show 2 ≤ n+1 by omega) (4*A+3))
  rw [←pow_add] at he
  exact h.trans (he.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))

theorem evTiming (hr : ∀ b ∈ B, 2 ≤ b) (hg : B.gcd id = 1) (hi : evIndependent B)
    (ha : a ∈ B) (hb : b ∈ B) (hp : epfPairGap a b) :
    ∃ C : ℕ, epvTiming B C := by
  obtain ⟨D,A,hD,hA,hd⟩ := evTiming_bound (hr a ha) (hr b hb) ha hb hp
  obtain ⟨E,hE,he⟩ := evIgnition hr hg hi
  let C := D+E+200*(200*A)+4*A+3
  have hc : D ≤ C := by unfold C; omega
  have hc' : E ≤ C := by unfold C; omega
  refine ⟨C,?_,?_,?_,?_⟩
  · unfold C
    omega
  · filter_upwards [eventually_ge_atTop 200] with n hn
    intro W K hW hw hK S hs hsw hm
    apply evTiming_dense hA hn ((Nat.mul_le_mul_right K
      (show 200*(200*A) ≤ C by unfold C; omega)).trans hK)
    apply hd n W K (by omega) ((Nat.mul_le_mul_right _ hc).trans hW) hw S hs hsw hm
    · omega
    rw [show n/100*(200*A) = A*(200*(n/100)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro W K hW hw S hs hsw hm
    apply evTiming_sparse (show 4*A+3 ≤ C by unfold C; omega) hn
    exact hd n W K hn ((Nat.mul_le_mul_right _ hc).trans hW) hw S hs hsw hm A (n+1)
      (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ n))
  exact Eventually.of_forall fun n a W K ha hW hw hK => he n a W K ha hW hw
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc')).trans hK)

end
end

section

section
open Finset Filter
open scoped Classical
variable {P : ℕ → ℕ → Prop} {w h k l m n i j : ℕ}

def evAt (B : Finset ℕ) (a l u : ℕ) : Prop :=
  ¬evBlocked B (evStrength B) a (a+l) (a+u)

def evReady (P : ℕ → ℕ → Prop) : Prop :=
  ∀ w : ℕ, ∃ h l : ℕ, w ≤ l ∧ l < h ∧ P l h

def evTarget (P : ℕ → ℕ → Prop) (w h : ℕ) : Prop :=
  ∃ l : ℕ, w ≤ l ∧ l < h ∧ P l h

noncomputable def evFirst (P : ℕ → ℕ → Prop) (w : ℕ) : ℕ :=
  if he : ∃ h : ℕ, evTarget P w h then Nat.find he else w+1

lemma evFirst_le (hl : w ≤ l) (hk : l < h) (he : P l h) :
    evFirst P w ≤ h := by
  have hh : evTarget P w h := ⟨l,hl,hk,he⟩
  rw [evFirst,dite_eq_left (show ∃ i, evTarget P w i from ⟨h,hh⟩)]
  exact Nat.find_min' _ hh

lemma evFirst_target (he : evReady P) (w : ℕ) : evTarget P w (evFirst P w) := by
  rw [evFirst,dite_eq_left (show ∃ i, evTarget P w i from he w)]
  exact Nat.find_spec _

lemma evFirst_gt (P : ℕ → ℕ → Prop) (w : ℕ) : w < evFirst P w := by
  unfold evFirst
  split
  next h =>
    obtain ⟨l,hl,hl',_⟩ := Nat.find_spec h
    exact hl.trans_lt hl'
  exact Nat.lt_succ_self _

noncomputable def evStop (P : ℕ → ℕ → Prop) (w : ℕ) : ℕ → ℕ
  | 0 => w
  | n+1 => evFirst P (evStop P w n)

lemma evStop_strict (P : ℕ → ℕ → Prop) (w : ℕ) : StrictMono (evStop P w) :=
  strictMono_nat_of_lt_succ fun i => by rw [evStop]; exact evFirst_gt _ _

lemma evStop_start (P : ℕ → ℕ → Prop) (w i : ℕ) : w ≤ evStop P w i := by
  simpa only [evStop] using (evStop_strict P w).monotone (Nat.zero_le i)

lemma evStop_target (he : evReady P) (w i : ℕ) :
    ∃ l : ℕ, evStop P w i ≤ l ∧ l < evStop P w (i+1) ∧ P l (evStop P w (i+1)) := by
  rw [evStop]
  exact evFirst_target he _

lemma evStop_le (hl : evStop P w n ≤ l) (hk : l < h) (he : P l h) :
    evStop P w (n+1) ≤ h := by
  rw [evStop]
  exact evFirst_le hl hk he

lemma evStop_exceeds (P : ℕ → ℕ → Prop) (w h : ℕ) :
    ∃ n : ℕ, h < evStop P w (n+1) :=
  ⟨h,(evStop_strict P w).id_le _⟩

noncomputable def evRank (P : ℕ → ℕ → Prop) (w h : ℕ) :=
  Nat.find (evStop_exceeds P w h)

lemma evRank_upper (P : ℕ → ℕ → Prop) (w h : ℕ) : h < evStop P w (evRank P w h + 1) :=
  Nat.find_spec (evStop_exceeds P w h)

lemma evRank_min (he : h < evStop P w (i+1)) : evRank P w h ≤ i :=
  Nat.find_min' (evStop_exceeds P w h) he

lemma evRank_mono (P : ℕ → ℕ → Prop) (w : ℕ) : Monotone (evRank P w) :=
  fun _ _ h => evRank_min (h.trans_lt (evRank_upper _ _ _))

lemma evRank_start (P : ℕ → ℕ → Prop) (hw : h ≤ w) :
    evRank P w h = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply evRank_min
  rw [evStop,evStop]
  exact hw.trans_lt (evFirst_gt _ _)

lemma evRank_iff : i < evRank P w h ↔ evStop P w (i+1) ≤ h := by
  constructor
  · intro hi
    exact le_of_not_gt (fun he => hi.not_ge (evRank_min he))
  intro he
  exact Nat.lt_of_succ_lt_succ ((evStop_strict P w).lt_iff_lt.mp
    (he.trans_lt (evRank_upper _ _ _)))

lemma evRank_lower (hw : w ≤ h) : evStop P w (evRank P w h) ≤ h := by
  generalize he : evRank P w h = i
  cases i with
  | zero => exact hw
  | succ i => exact evRank_iff.mp (by omega)

lemma evRank_step (hw : w ≤ k) (hl : k ≤ l) (hk : l < h) (he : P l h) :
    evRank P w k < evRank P w h :=
  evRank_iff.mpr (evStop_le ((evRank_lower hw).trans hl) hk he)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evRank_chain {P : ℕ → ℕ → Prop} (he : evReady P)
    (hmon : ∀ l u v, u ≤ v → P l u → P l v) (hw : w ≤ h) :
    let m := evRank P w h
    ∃ z : ℕ → ℕ, w ≤ z 0 ∧ z m = h ∧ (∀ n < m, z n < z (n+1)) ∧
      (∀ n < m, P (z n) (z (n+1))) ∧
      ∀ n < m, ∀ y : ℕ, y < z (n+1) → evRank P w y ≤ n+1 := by
  let m := evRank P w h
  choose f hf using evStop_target he w
  let z (n : ℕ) := if n < m then f n else h
  have hl (n : ℕ) (hn : n ≤ m) : evStop P w n ≤ z n := by
    unfold z
    split
    · exact (hf n).1
    next h₀ =>
      rw [show n = m by omega]
      exact evRank_lower hw
  have hu (n : ℕ) (hn : n ≤ m) : z n < evStop P w (n+1) := by
    unfold z
    split
    · exact (hf n).2.1
    next h₀ =>
      rw [show n = m by omega]
      exact evRank_upper _ _ _
  refine ⟨z,hl 0 (Nat.zero_le m),by simp [z,m],?_,?_,?_⟩
  · intro n hn
    exact (hu n hn.le).trans_le (hl _ hn)
  · intro n hn
    apply hmon _ _ _ (hl _ hn)
    show P (if n < m then f n else h) _
    rw [ite_eq_left hn]
    exact (hf n).2.2
  intro n hn y hy
  exact evRank_min (hy.trans (hu _ hn))

structure evWide (B : Finset ℕ) (C : ℕ) : Prop where
  pos : 1 ≤ C
  absolute : ∀ t H h k : ℕ, 1 ≤ H → 1 ≤ h → t+H ≤ 2^h → C*H*h^3 ≤ k →
    evAt B t H (H+k)
  pair : ∀ t u H h k : ℕ, 1 ≤ H → 1 ≤ h → C*H ≤ u-t → u-t ≤ H*2^h → C*H*h^3 ≤ k →
    evAt B t H (H+k) ∨ evAt B u H (H+k)

lemma evWide_of (hr : ∀ b ∈ B, 2 ≤ b) (ha : a ∈ B) (hb : b ∈ B)
    (hcop : Nat.Coprime a b) (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, evWide B C := by
  obtain ⟨C,hC,h1,h2⟩ := evBlocked_input hr ha hb hcop hi
  refine ⟨C,hC,?_,?_⟩
  · intro t H h k hH hh ht hk
    simpa only [evAt,add_assoc] using h1 t H h k hH hh ht hk
  intro t u H h k hH hh ht ht' hk
  specialize h2 t u H h k hH hh ht ht' hk
  unfold evAt
  rw [←add_assoc,←add_assoc u]
  exact Classical.or_iff_not_imp_left.mpr fun hn => h2 (not_not.mp hn)

lemma evWide.ready (hw : evWide B C) (a : ℕ) :
    evReady (evAt B a) := by
  intro w
  let h := a+(w+1)
  have hh : 1 ≤ h := by unfold h; omega
  have hc := hw.pos
  exact ⟨w+1 + C*(w+1)*h^3,w+1,by omega,Nat.lt_add_of_pos_right (by positivity),
    hw.absolute a (w+1) h _ (Nat.succ_pos _) hh Nat.lt_two_pow_self.le le_rfl⟩

lemma evAt_mono (h : u ≤ v) (he : evAt B a w u) : evAt B a w v := by
  rintro ⟨x,r,hr,hx⟩
  refine he ⟨x,r,hr,fun i => ⟨(hx i).1,?_⟩⟩
  apply le_trans _ (hx i).2
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right (Nat.add_le_add_left h a) _))

noncomputable def evG (B : Finset ℕ) (W a h : ℕ) := evRank (evAt B a) (8*W) h

lemma evG_chain (h3 : B.card = 3) (hr : ∀ b ∈ B, 2 ≤ b) (he : evWide B C)
    (hw : 8*W ≤ h) (a : ℕ) :
    let m := evG B W a h
    ∃ v : ℕ → ℕ, a+8*W ≤ v 0 ∧ v m = a+h ∧
      (∀ n < m, v n < v (n+1)) ∧
      (∀ n < m, epfRelation B (evAllowance B (evStrength B)) a (v n) (v (n+1))) ∧
      ∀ n < m, ∀ y : ℕ, a+y < v (n+1) → evG B W a y ≤ n+1 := by
  obtain ⟨z,hz,hz',h₁,h₂,h₃⟩ := evRank_chain (he.ready a)
    (fun _ _ _ => evAt_mono) hw
  exact ⟨fun n => a+z n,Nat.add_le_add_left hz _,congrArg (a+·) hz',
    fun n hn => Nat.add_lt_add_left (h₁ n hn) _,
    fun n hn => evRelation h3 hr (Nat.le_add_right _ _) (h₂ n hn),
    fun n hn y hy => h₃ n hn y (Nat.lt_of_add_lt_add_left hy)⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evRate (f : ℕ → ℕ) (hf : Monotone f) (hL : 1 ≤ L)
    (he : ∀ i : ℕ, i+L ≤ j → f i < f (i+L)) :
    j ≤ L*(f j - f 0 + 1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < L
    · exact hj.le.trans (by rw [mul_add,mul_one]; omega)
    have h₀ : j-L+L = j := Nat.sub_add_cancel (by omega)
    have h₁ := ih (j-L) (by omega) (fun i hi => he i (by omega))
    have h₂ := he (j-L) h₀.le
    rw [h₀] at h₂
    have h₃ := hf (Nat.zero_le (j-L))
    have h₄ : f (j-L)-f 0+1 ≤ f j-f 0 := by omega
    have h₅ := h₁.trans (Nat.mul_le_mul_left _ h₄)
    rw [mul_add,mul_one]
    omega

def evCost (C n : ℕ) := (C+4)*(Nat.log 2 (n+2)+1)

lemma evCost_pos (C n : ℕ) : 1 ≤ evCost C n := by
  unfold evCost
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

lemma evCost_width (hC : 1 ≤ C) (hw : 1 ≤ w) :
    w + C*w*(n+2)^3 ≤ w*2^(evCost C n) := by
  have hh : 1 + C*(n+2)^3 ≤ (C+1)*(n+2)^3 := by
    rw [add_mul,one_mul]
    have := show 0 < (n+2)^3 by positivity
    omega
  have hh' := hh.trans (evIgnite_length (C+1) (n+2))
  unfold evCost
  rw [show C+1+3=C+4 by omega] at hh'
  rw [show w + C*w*(n+2)^3 = w*(1+C*(n+2)^3) by ring]
  exact Nat.mul_le_mul_left w hh'

lemma evCost_step (hC : 1 ≤ C) (hw : 1 ≤ w) (i n : ℕ) :
    w*2^i+C*(w*2^i)*(n+2)^3 ≤ w*2^(i+evCost C n) := by
  rw [pow_add,←mul_assoc w]
  exact evCost_width hC (Nat.mul_pos hw (Nat.two_pow_pos i))

lemma evG_mono (B : Finset ℕ) (W a : ℕ) : Monotone (evG B W a) :=
  evRank_mono _ _

lemma evG_step (hW : 8*W ≤ w) (hw : w < u) (hu : evAt B a w u) :
    evG B W a w < evG B W a u :=
  evRank_step hW le_rfl hw hu

lemma evG_pair (he : evWide B C) (hW : 8*W ≤ w) (hw : 1 ≤ w)
    (hl : w*2^j ≤ b-a) (hu : b-a ≤ w*2^n) :
    j ≤ evCost C n * ((evG B W a (w*2^j) - evG B W a w) +
      (evG B W b (w*2^j) - evG B W b w) + 1) := by
  let f (i : ℕ) := evG B W a (w*2^i) + evG B W b (w*2^i)
  have hc := he.pos
  have hmono : Monotone (fun i : ℕ => w*2^i) :=
    fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  have hm : Monotone f := fun _ _ h =>
    Nat.add_le_add (evG_mono _ _ _ (hmono h)) (evG_mono _ _ _ (hmono h))
  have hi (i : ℕ) (h : i+evCost C n ≤ j) : f i < f (i+evCost C n) := by
    let l := w*2^i
    let k := C*l*(n+2)^3
    have hw' : w ≤ l := by simpa [l] using Nat.mul_le_mul_left w (Nat.two_pow_pos i)
    have hl' : 1 ≤ l := hw.trans hw'
    have hk : 0 < k := by unfold k; positivity
    have hv : l+k ≤ w*2^(i+evCost C n) := evCost_step hc hw i n
    have hv' : l < w*2^(i+evCost C n) := (Nat.lt_add_of_pos_right hk).trans_le hv
    have h₁ : C*l ≤ b-a := by
      have hh : C*l ≤ k := by
        simpa [k] using Nat.mul_le_mul_left (C*l) (show 0 < (n+2)^3 by positivity)
      exact hh.trans ((Nat.le_add_left _ _).trans (hv.trans ((hmono h).trans hl)))
    have h₂ : b-a ≤ l*2^(n+2) :=
      hu.trans (Nat.mul_le_mul hw' (Nat.pow_le_pow_right (by decide) (by omega)))
    rcases he.pair a b l (n+2) k hl' (by omega) h₁ h₂ le_rfl with hA|hB
    · exact Nat.add_lt_add_of_lt_of_le (evG_step (hW.trans hw') hv' (evAt_mono hv hA))
        (evG_mono _ _ _ hv'.le)
    exact Nat.add_lt_add_of_le_of_lt (evG_mono _ _ _ hv'.le)
      (evG_step (hW.trans hw') hv' (evAt_mono hv hB))
  apply (evRate f hm (evCost_pos _ _) hi).trans
  apply Nat.mul_le_mul_left
  simp only [f,pow_zero,mul_one]
  omega

lemma evG_absolute (he : evWide B C) (hW : 8*W ≤ w) (hw : 1 ≤ w)
    (ha : a ≤ 2^n) (hu : w*2^j ≤ 2^n) :
    j ≤ evCost C n * (evG B W a (w*2^j) + 1) := by
  let f (i : ℕ) := evG B W a (w*2^i)
  have hc := he.pos
  have hmono : Monotone (fun i : ℕ => w*2^i) :=
    fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  have hm : Monotone f := fun _ _ h => evG_mono _ _ _ (hmono h)
  have hi (i : ℕ) (h : i+evCost C n ≤ j) : f i < f (i+evCost C n) := by
    let l := w*2^i
    let k := C*l*(n+2)^3
    have hw' : w ≤ l := by simpa [l] using Nat.mul_le_mul_left w (Nat.two_pow_pos i)
    have hl' : 1 ≤ l := hw.trans hw'
    have hk : 0 < k := by unfold k; positivity
    have hv : l+k ≤ w*2^(i+evCost C n) := evCost_step hc hw i n
    have hv' : l < w*2^(i+evCost C n) := (Nat.lt_add_of_pos_right hk).trans_le hv
    have h₁ : a+l ≤ 2^(n+2) := by
      have hh := hv'.le.trans ((hmono h).trans hu)
      rw [pow_add]
      norm_num
      omega
    exact evG_step (hW.trans hw') hv' (evAt_mono hv
      (he.absolute a l (n+2) k hl' (by omega) h₁ le_rfl))
  exact (evRate f hm (evCost_pos _ _) hi).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.sub_le _ _) _))

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evShare (w : ℕ) (S : Finset ℕ) (X : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ S → epvWindow w T → ∑ a ∈ T, X a ≤ M

lemma epvWindow.subset (hh : epvWindow w S) (ht : T ⊆ S) : epvWindow w T :=
  fun a ha b hb => hh a (ht ha) b (ht hb)

lemma epvWindow.mono (hh : epvWindow w S) (hw : w ≤ H) : epvWindow H S :=
  fun a ha b hb => (hh a ha b hb).trans hw

lemma epvSeparated.subset (hs : epvSeparated w S) (ht : T ⊆ S) : epvSeparated w T :=
  fun a ha b hb => hs a (ht ha) b (ht hb)

lemma evShare.subset (hs : evShare w S X M) (ht : T ⊆ S) : evShare w T X M :=
  fun U hu => hs U (hu.trans ht)

lemma evShare.nonneg (hs : evShare w S X M) : 0 ≤ M := by
  simpa using hs ∅ (empty_subset _) (by simp [epvWindow])

lemma evNet (h : 1 ≤ w) (S : Finset ℕ) :
    ∃ T : Finset ℕ, T ⊆ S ∧ epvSeparated w T ∧
      ∀ a ∈ S, ∃ y ∈ T, 2*Nat.dist a y < w := by
  have hn : (S.powerset.filter (epvSeparated w)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [epvSeparated]⟩⟩
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image _ Finset.card hn
  obtain ⟨ht,hs⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht
  refine ⟨T,hsub,hs,?_⟩
  intro a ha
  by_contra! h'
  have hn : a ∉ T := by
    intro ht
    have := h' a ht
    rw [Nat.dist_self] at this
    omega
  have hs' : epvSeparated w (insert a T) := by
    intro b hb c hc hbc
    rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc with he|hc
    · omega
    · specialize h' c hc
      unfold Nat.dist at h'
      omega
    · subst c
      specialize h' b hb
      unfold Nat.dist at h'
      omega
    exact hs b hb c hc hbc
  exact (card_lt_card (ssubset_insert hn)).not_ge (hmax _ (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha hsub),hs'⟩))

lemma evShare.net (hs : evShare w S X M) (h : 1 ≤ w) :
    ∃ T : Finset ℕ, T ⊆ S ∧ epvSeparated w T ∧ ∑ a ∈ S, X a ≤ T.card*M := by
  obtain ⟨T,ht,hsep,hn⟩ := evNet h S
  choose! f hf using hn
  refine ⟨T,ht,hsep,?_⟩
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=T) (fun a ha => (hf a ha).1) X,←nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro y _
  apply hs _ (filter_subset _ _)
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hx := (hf a ha).2
  have hy := (hf b hb).2
  rw [ha'] at hx
  rw [hb'] at hy
  unfold Nat.dist at hx hy
  omega

lemma evShare.scale (hs : evShare w S X M) (hw : 1 ≤ w) (hh : w ≤ H) :
    evShare H S X (3*H/w*M) := by
  intro T ht hd
  obtain ⟨U,hu,hsep,hs'⟩ := (hs.subset ht).net hw
  have hc : U.card ≤ 3*H/w := by
    apply evSeparated_count hw hsep
    intro a ha b hb
    have hu' := hd a (hu ha) b (hu hb)
    have h₀ := Nat.mod_add_div (3*H) w
    have h₁ := Nat.mod_lt (3*H) hw
    rw [mul_comm _ w]
    omega
  apply hs'.trans
  apply mul_le_mul_of_nonneg_right _ hs.nonneg
  apply (le_div_iff₀ (show (0:ℝ) < w by positivity)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hw).mp hc

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evFew (B : Finset ℕ) (U : ℕ → ℕ) (L K w : ℕ) : Prop :=
  ∀ S : Finset ℕ, epvWindow (K*w) S → epvSeparated w S →
    (∀ a ∈ S, ¬evAt B a w (U w)) → S.card ≤ L

structure evRoutine (B : Finset ℕ) (U : ℕ → ℕ) (ρ : ℝ) (L : ℕ) : Prop where
  pos : 1 < ρ
  ratio : ∀ᶠ w : ℕ in atTop, w < U w ∧ (U w:ℝ) ≤ ρ*w
  large : ∀ᶠ w : ℕ in atTop, ∀ a, 16*a ≤ w → evAt B a w (U w)
  few : ∀ K : ℕ, ∀ᶠ w : ℕ in atTop, evFew B U L K w

lemma evFew.total (hf : evFew B U L K u) (hw : 1 ≤ w) (hu : w ≤ u)
    (hs : evShare w S X M) (hd : epvWindow (K*u) S)
    (he : ∀ a ∈ S, ¬evAt B a u (U u)) :
    ∑ a ∈ S, X a ≤ L*(3*u/w*M) := by
  obtain ⟨T,ht,hsep,hh⟩ := (hs.scale hw hu).net (hw.trans hu)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hf T (hd.subset ht) hsep (fun a ha => he a (ht ha))))
    (hs.scale hw hu).nonneg)

lemma evScore_le (hs : 0 < s) (hs' : s ≤ 1) (hx : ∀ a ∈ S, 0 ≤ X a)
    (f : ℕ → ℕ) : ∑ a ∈ S, s^(f a)*X a ≤ ∑ a ∈ S, X a :=
  sum_le_sum (fun a ha => mul_le_of_le_one_left (hx a ha) (pow_le_one₀ hs.le hs'))

lemma evScore_step (hs : 0 < s) (hs' : s ≤ 1) (hx : ∀ a ∈ S, 0 ≤ X a)
    (hW : 8*W ≤ u) (hu : u < v) (hv : v ≤ H) (he : ∀ a ∈ S, evAt B a u v) :
    ∑ a ∈ S, s^(evG B W a H - evG B W a u)*X a ≤
    s * ∑ a ∈ S, s^(evG B W a H - evG B W a v)*X a := by
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [←mul_assoc,←pow_succ']
  apply mul_le_mul_of_nonneg_right _ (hx a ha)
  apply pow_le_pow_of_le_one hs.le hs'
  have := evG_step hW hu (he a ha)
  have := evG_mono B W a hv
  omega

lemma evSingle_aux (hs : 0 < s) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hu : (v:ℝ) ≤ ρ*u) (hA : 3*L+s*ρ*A ≤ A) :
    s*(A*(v/w*M)) + L*(3*u/w*M) ≤ A*(u/w*M) := by
  calc s*(A*(v/w*M)) + L*(3*u/w*M)
    _ ≤ s*(A*((ρ*u)/w*M)) + L*(3*u/w*M) := by
      gcongr
    _ = (3*L+s*ρ*A)*(u/w*M) := by ring
    _ ≤ A*(u/w*M) := mul_le_mul_of_nonneg_right hA (by positivity)

lemma evSingle_terminal (hm : 0 ≤ M) (hu : (H:ℝ) ≤ ρ*u) (hA : 3*ρ ≤ A) :
    3*H/w*M ≤ A*(u/w*M) := by
  rw [show A*(u/w*M) = A*u/w*M by ring]
  apply mul_le_mul_of_nonneg_right _ hm
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hu,mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) u)]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evBranch (B : Finset ℕ) (s A : ℝ) : Prop :=
  ∀ K : ℕ, ∀ᶠ W : ℕ in atTop, ∀ w H : ℕ, 8*W ≤ w → w ≤ H → H ≤ K*w →
    ∀ S : Finset ℕ, epvWindow H S → ∀ X : ℕ → ℝ, (∀ a ∈ S, 0 ≤ X a) →
    ∀ M : ℝ, evShare w S X M →
    ∑ a ∈ S, s^(evG B W a H - evG B W a w)*X a ≤ A*M

lemma evBranch_ind {u : ℕ} {S : Finset ℕ} (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 ≤ A) (hA : 3*L+s*ρ*A ≤ A)
    (hA' : 3*ρ ≤ A) (hw : 1 ≤ w) (hW : 8*W ≤ w) (hH : H ≤ K*w)
    (hU : ∀ i ≥ w, i < U i ∧ (U i:ℝ) ≤ ρ*i ∧ evFew B U L K i)
    (hu : w ≤ u) (hv : u ≤ H) (hd : epvWindow H S)
    (hx : ∀ a ∈ S, 0 ≤ X a) (hm : evShare w S X M) :
    ∑ a ∈ S, s^(evG B W a H - evG B W a u)*X a ≤ A*(u/w*M) := by
  obtain ⟨hl,hr,hf⟩ := hU u hu
  by_cases he : U u ≤ H
  · rw [←sum_filter_add_sum_filter_not S (fun a => evAt B a u (U u))]
    apply le_trans _ (evSingle_aux (w:=w) hs ha hm.nonneg hr hA)
    apply add_le_add
    · let T := S.filter fun a => evAt B a u (U u)
      have ht : T ⊆ S := filter_subset _ _
      have hx' (a) (ha : a ∈ T) := hx a (ht ha)
      apply (evScore_step hs hs' hx' (hW.trans hu) hl he
        (fun a ha => (mem_filter.mp ha).2)).trans
      apply mul_le_mul_of_nonneg_left _ hs.le
      exact evBranch_ind hs hs' ha hA hA' hw hW hH hU (hu.trans hl.le) he
        (hd.subset ht) hx' (hm.subset ht)
    let T := S.filter fun a => ¬evAt B a u (U u)
    have ht : T ⊆ S := filter_subset _ _
    apply (evScore_le hs hs' (fun a ha => hx a (ht ha)) _).trans
    exact hf.total hw hu (hm.subset ht) ((hd.subset ht).mono
      (hH.trans (Nat.mul_le_mul_left _ hu))) (fun a ha => (mem_filter.mp ha).2)
  apply (evScore_le hs hs' hx _).trans
  apply ((hm.scale hw (hu.trans hv)) S Subset.rfl hd).trans
  exact evSingle_terminal hm.nonneg ((Nat.cast_le.mpr (le_of_not_ge he)).trans hr) hA'
termination_by H-u
decreasing_by omega

lemma evBranch_of (hr : evRoutine B U ρ L) (hs : 0 < s) (hs' : s*ρ < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ evBranch B s A := by
  let A := max (3*ρ) (3*L/(1-s*ρ))
  have hA' : 3*ρ ≤ A := le_max_left _ _
  have ha : 1 ≤ A := by linarith only [hA',hr.pos]
  have hA : 3*L+s*ρ*A ≤ A := by
    have hh : 3*L/(1-s*ρ) ≤ A := le_max_right _ _
    linarith only [(div_le_iff₀ (sub_pos.mpr hs')).mp hh]
  have hs₁ : s ≤ 1 := by nlinarith only [hs,hs',hr.pos]
  refine ⟨A,ha,?_⟩
  intro K
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hr.ratio.and (hr.few K))
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with W hW hw
  intro w H h h' h'' S hd X hx M hm
  have hw' : 1 ≤ w := by omega
  have hu (i) (hi : w ≤ i) : i < U i ∧ (U i:ℝ) ≤ ρ*i ∧ evFew B U L K i := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := hD i (by omega)
    exact ⟨h1,h2,h3⟩
  have hh := evBranch_ind hs hs₁ (by linarith : 0 ≤ A) hA hA' hw' h h'' hu
    le_rfl h' hd hx hm
  simpa only [div_self (show (w:ℝ) ≠ 0 by positivity),one_mul] using hh

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evThreshold (E d : ℕ) := E*(Nat.log 2 d+1)

lemma evLog_pow (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 2 n]
    rcases n with _|_|n
    · norm_num
    · norm_num
    nlinarith only [ih,Nat.zero_le (n^2),Nat.zero_le n]

lemma evLog_square (hn : 1 ≤ n) : (Nat.log 2 n+1)^2 ≤ 4*n :=
  (evLog_pow _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega)))

lemma evLog_product {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Nat.log 2 ((d+1)*2^m+2)+1 ≤ (Nat.log 2 d+1)*(m+4) := by
  have hh : (d+1)*2^m+2 < 2^(Nat.log 2 d+1+m+2) := by
    rw [pow_add _ _ 2,pow_add _ _ m]
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    have hu' : (d+1)*2^m ≤ 2^(Nat.log 2 d+1)*2^m := Nat.mul_le_mul_right (2^m) hu
    have hp : 0 < 2^m := Nat.two_pow_pos _
    nlinarith
  have := Nat.log_lt_of_lt_pow (by omega) hh
  nlinarith

lemma evLog_large (h : m = 16*D+1) : D*(m+4) < 2^m := by
  have := evLog_pow m
  subst m
  nlinarith

def evLong (C E J : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → evCost C ((d+1)*J)*(2*evThreshold E d+1) < d*J

lemma evLong_exists (C E : ℕ) : ∃ J : ℕ, 1 ≤ J ∧ evLong C E J := by
  let D := 4*(C+4)*(2*E+1)
  let m := 16*D+1
  have hm : D*(m+4) < 2^m := evLog_large rfl
  refine ⟨2^m,Nat.two_pow_pos _,?_⟩
  intro d hd
  let l := Nat.log 2 d+1
  have he : evCost C ((d+1)*2^m) ≤ (C+4)*(l*(m+4)) :=
    Nat.mul_le_mul_left _ (evLog_product hd m)
  have he' : 2*evThreshold E d+1 ≤ (2*E+1)*l := by
    unfold evThreshold l
    nlinarith
  apply (Nat.mul_le_mul he he').trans_lt
  calc (C+4)*(l*(m+4))*((2*E+1)*l)
    _ = (C+4)*(2*E+1)*(m+4)*l^2 := by ring
    _ ≤ (C+4)*(2*E+1)*(m+4)*(4*d) :=
          Nat.mul_le_mul_left _ (evLog_square hd)
    _ = d*(D*(m+4)) := by unfold D; ring
    _ < d*2^m := Nat.mul_lt_mul_of_pos_left hm hd

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

noncomputable def evToll (A δ : ℝ) (E d : ℕ) := A*δ^evThreshold E d

lemma evToll_le (ha : 1 ≤ A) (hs : 0 < δ) (he : δ^E < 1/(8*A)) {d : ℕ}
    (hd : 1 ≤ d) :
    evToll A δ E d ≤ 1/(2*d) - 1/(2*((d:ℝ)+1)) := by
  let l := Nat.log 2 d+1
  have ha' : 0 < A := by linarith
  have h₀ : (8*A*δ^E)^l ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp he |>.le
  have h₁ : 2*A ≤ (2*A)^l := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2*A)
      (show 1 ≤ l by unfold l; omega)
  have h₂ : (d:ℝ)+1 ≤ 2^l := by
    exact_mod_cast (show d+1 ≤ 2^l from Nat.lt_pow_succ_log_self (by decide : 1 < 2) d)
  have h₃ : (d:ℝ)*((d:ℝ)+1) ≤ 4^l := by
    apply (mul_le_mul (by linarith : (d:ℝ) ≤ 2^l) h₂ (by positivity) (by positivity)).trans
    rw [←mul_pow]
    norm_num
  have hh : 2*A*(d*((d:ℝ)+1))*(δ^E)^l ≤ 1 := by
    apply le_trans _ h₀
    rw [mul_pow,show 8*A = (2*A)*4 by ring,mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₃ (by positivity) (by positivity))
      (by positivity)
  have hd' : (0:ℝ) < d := by positivity
  unfold evToll evThreshold
  rw [pow_mul]
  change A*(δ^E)^l ≤ _
  rw [show 1/(2*(d:ℝ)) - 1/(2*((d:ℝ)+1)) =
    1/(2*d*((d:ℝ)+1)) by field_simp; ring,le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma evToll_exists (ha : 1 ≤ A) (hs : 0 < δ) (hs' : δ < 1) :
    ∃ E : ℕ, ∀ k : ℕ, ∑ i ∈ range k, evToll A δ E (i+1) ≤ 1/2 := by
  have ha' : 0 < A := by linarith
  obtain ⟨E,he⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(8*A) by positivity) hs'
  refine ⟨E,?_⟩
  intro k
  let f (i : ℕ) : ℝ := 1/(2*((i:ℝ)+1))
  have hh (i : ℕ) : evToll A δ E (i+1) ≤ f i - f (i+1) := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using evToll_le (d:=i+1) ha hs he (Nat.succ_pos i)
  apply (Finset.sum_le_sum (s:=range k) (fun i _ => hh i)).trans
  rw [sum_range_sub']
  exact sub_le_self _ (by unfold f; positivity) |>.trans (by norm_num [f])

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evWidth (W J i : ℕ) := 8*W*2^(i*J)

lemma evWidth_zero (W J : ℕ) : evWidth W J 0 = 8*W := by simp [evWidth]

lemma evWidth_mul (W J i j : ℕ) :
    evWidth W J (i+j) = evWidth W J i * 2^(j*J) := by
  rw [evWidth,evWidth,add_mul,pow_add,←mul_assoc (8*W)]

lemma evWidth_succ (W J i : ℕ) :
    evWidth W J (i+1) = 2^J*evWidth W J i := by
  rw [evWidth_mul,one_mul,mul_comm]

lemma evWidth_mono (W J : ℕ) : Monotone (evWidth W J) :=
  fun i j h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ h))

lemma evWidth_ge (W J i : ℕ) : 8*W ≤ evWidth W J i := by
  simpa only [evWidth_zero] using evWidth_mono W J (Nat.zero_le i)

noncomputable def evGrade (B : Finset ℕ) (W J a i : ℕ) :=
  evG B W a (evWidth W J i)

lemma evGrade_mono (B : Finset ℕ) (W J a : ℕ) : Monotone (evGrade B W J a) :=
  (evG_mono B W a).comp (evWidth_mono W J)

noncomputable def evLast (B : Finset ℕ) (W J E a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
      let i := evLast B W J E a k
      if evThreshold E (k+1-i) ≤ evGrade B W J a (k+2) - evGrade B W J a i then k+1 else i

lemma evLast_le (B : Finset ℕ) (W J E a k : ℕ) : evLast B W J E a k ≤ k := by
  induction k with
  | zero => simp [evLast]
  | succ k ih =>
    rw [evLast]
    split <;> omega

lemma evLast_marked (he : evLast B W J E a k = i) (hf : evLast B W J E a (k+1) = k+1) :
    evThreshold E (k+1-i) ≤ evGrade B W J a (k+2)-evGrade B W J a i := by
  have hh := evLast_le B W J E a k
  rw [evLast,he] at hf
  split at hf <;> omega

lemma evLast_skipped (he : evLast B W J E a (k+1) = i) (hi : i < k+1) :
    evLast B W J E a k = i ∧
    evGrade B W J a (k+2)-evGrade B W J a i < evThreshold E (k+1-i) := by
  rw [evLast] at he
  split at he
  · omega
  next h =>
    rw [←he]
    exact ⟨rfl,lt_of_not_ge h⟩

lemma evLast_back (he : evLast B W J E a k = i) : evLast B W J E a i = i := by
  induction k with
  | zero =>
    rw [evLast] at he
    rw [←he,evLast]
  | succ k ih =>
    have hh := evLast_le B W J E a (k+1)
    by_cases h : i < k+1
    · exact ih (evLast_skipped he h).1
    rw [show i = k+1 by omega]
    omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

lemma evGrade_pair (he : evWide B C) (hw : 1 ≤ W) (hi : i ≤ k)
    (hl : evWidth W J k ≤ b-a) (hu : b-a ≤ evWidth W J (k+1)) :
    (k-i)*J ≤ evCost C ((k-i+1)*J) *
    ((evGrade B W J a (k+1) - evGrade B W J a i) +
      (evGrade B W J b (k+1) - evGrade B W J b i) + 1) := by
  let w := evWidth W J i
  have hw' : 1 ≤ w := (show 1 ≤ 8*W by omega).trans (evWidth_ge W J i)
  have he₁ : w*2^((k-i)*J) = evWidth W J k := by
    unfold w
    rw [←evWidth_mul,Nat.add_sub_of_le hi]
  have he₂ : w*2^((k-i+1)*J) = evWidth W J (k+1) := by
    unfold w
    rw [←evWidth_mul,←add_assoc,Nat.add_sub_of_le hi]
  have h := evG_pair he (evWidth_ge W J i) hw' (he₁.le.trans hl) (hu.trans he₂.ge)
  rw [he₁] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.sub_le_sub_right (evGrade_mono _ _ _ _ (Nat.le_succ k)) _)
    (Nat.sub_le_sub_right (evGrade_mono _ _ _ _ (Nat.le_succ k)) _)

lemma evLast_close (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (ha : evLast B W J E a k = i) (hb : evLast B W J E b k = i)
    (hu : b-a ≤ evWidth W J (k+1)) : b-a ≤ evWidth W J (i+1) := by
  induction k with
  | zero =>
    rw [evLast] at ha
    rwa [←ha]
  | succ k ih =>
    have hh := evLast_le B W J E a (k+1)
    by_cases h : i = k+1
    · rwa [h]
    have hi : i < k+1 := by omega
    obtain ⟨ha',ha''⟩ := evLast_skipped ha hi
    obtain ⟨hb',hb''⟩ := evLast_skipped hb hi
    apply ih ha' hb'
    by_contra! h'
    have h₀ := evGrade_pair he hw hi.le h'.le hu
    rw [show k+1+1=k+2 by omega] at h₀
    have h₁ := hJ (k+1-i) (by omega)
    exact h₁.not_ge (h₀.trans (Nat.mul_le_mul_left _ (by omega)))

lemma evLast_shrink (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (hd : epvWindow (evWidth W J (k+1)) S)
    (hh : ∀ a ∈ S, evLast B W J E a k = i) :
    epvWindow (evWidth W J (i+1)) S :=
  fun _ ha _ hb => evLast_close he hw hJ (hh _ ha) (hh _ hb) (hd _ ha _ hb)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

noncomputable def evWeight (B : Finset ℕ) (W J : ℕ) (s δ : ℝ) (i a : ℕ) :=
  s^(evGrade B W J a (i+1))*δ^(evGrade B W J a (i+1)+evGrade B W J a i)

lemma evWeight_pos (hs : 0 < s) (hδ : 0 < δ) (B : Finset ℕ) (W J i a : ℕ) :
    0 < evWeight B W J s δ i a := by
  unfold evWeight
  positivity

lemma evWeight_mono (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hi : i ≤ k) :
    (s*δ^2)^(evGrade B W J a (k+1)) ≤ evWeight B W J s δ i a := by
  rw [evWeight,mul_pow,←pow_mul]
  have h₀ := evGrade_mono B W J a (Nat.add_le_add_right hi 1)
  have h₁ := evGrade_mono B W J a (show i ≤ i+1 by omega)
  exact mul_le_mul (pow_le_pow_of_le_one hs.le hs' h₀)
    (pow_le_pow_of_le_one hδ.le hδ' (by omega)) (by positivity) (by positivity)

lemma evWeight_aux (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ha : i ≤ j) (hb : j ≤ k) (hc : k ≤ m) (he : n ≤ m-i) :
    s^m*δ^(m+k) ≤ δ^n*(s^(m-k)*(s^j*δ^(j+i))) := by
  calc s^m*δ^(m+k)
    _ ≤ s^(m-k+j)*δ^(n+(j+i)) :=
      mul_le_mul (pow_le_pow_of_le_one hs.le hs' (by omega))
        (pow_le_pow_of_le_one hδ.le hδ' (by omega)) (by positivity) (by positivity)
    _ = _ := by rw [pow_add,pow_add δ n]; ring

lemma evWeight_transfer (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : evLast B W J E a k = i) (hf : evLast B W J E a (k+1) = k+1) :
    evWeight B W J s δ (k+1) a ≤ δ^(evThreshold E (k+1-i))*
    (s^(evGrade B W J a (k+2)-evGrade B W J a (k+1))*evWeight B W J s δ i a) := by
  have hi := evLast_le B W J E a k
  rw [he] at hi
  exact evWeight_aux hs hs' hδ hδ' (evGrade_mono _ _ _ _ (Nat.le_succ i))
    (evGrade_mono _ _ _ _ (Nat.add_le_add_right hi 1))
    (evGrade_mono _ _ _ _ (Nat.le_succ (k+1))) (evLast_marked he hf)

lemma evWeight_zero (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < s)
    (B : Finset ℕ) (W J a : ℕ) :
    evWeight B W J s δ 0 a ≤ s^(evGrade B W J a 1 - evGrade B W J a 0) * 1 := by
  have h₀ : evGrade B W J a 0 = 0 := by
    rw [evGrade,evWidth_zero,evG,evRank_start _ le_rfl]
  rw [h₀,Nat.sub_zero,mul_one]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ.le hδ')

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

lemma evTriangle (F G : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, ∑ i ∈ range k, G (k-i)*F i =
    ∑ i ∈ range N, (∑ j ∈ range (N-1-i), G (j+1))*F i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,←sum_add_distrib,sum_range_succ _ N]
    simp only [Nat.add_sub_cancel,Nat.sub_self,range_zero,sum_empty,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    have he : N-i = N-1-i+1 := by omega
    rw [he,sum_range_succ,add_mul]

lemma evTriangle_sum (F G : ℕ → ℝ) (N : ℕ)
    (hf : ∀ i, 0 ≤ F i) (hg : ∀ k, ∑ j ∈ range k, G (j+1) ≤ 1/2)
    (hr : ∀ k, F (k+1) ≤ ∑ i ∈ range (k+1), G (k+1-i)*F i) :
    ∑ i ∈ range N, F i ≤ 2*F 0 := by
  have hh : ∑ k ∈ range N, F k ≤ F 0 +
      ∑ k ∈ range N, ∑ i ∈ range k, G (k-i)*F i := by
    rcases N with _|n
    · simpa using hf 0
    rw [sum_range_succ',sum_range_succ' _ n]
    simpa [add_comm] using add_le_add_left (Finset.sum_le_sum (s:=range n)
      (fun i _ => hr i)) (F 0)
  rw [evTriangle] at hh
  have hu : ∑ i ∈ range N, (∑ j ∈ range (N-1-i), G (j+1))*F i ≤
      (1/2)*∑ i ∈ range N, F i := by
    rw [mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hg _) (hf i))
  linarith only [hh,hu]

lemma evMaximal_mass (S : Finset ℕ) (Q : ℕ → Prop) (w : ℕ) (X : ℕ → ℝ) :
    ∃ T : Finset ℕ, T ⊆ S ∧ epvWindow w T ∧ (∀ a ∈ T, Q a) ∧
      ∀ V : Finset ℕ, V ⊆ S → epvWindow w V → (∀ a ∈ V, Q a) →
        ∑ a ∈ V, X a ≤ ∑ a ∈ T, X a := by
  let R (T : Finset ℕ) := epvWindow w T ∧ (∀ a ∈ T, Q a)
  have hn : (S.powerset.filter R).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [R,epvWindow]⟩⟩
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image _ (fun T => ∑ a ∈ T, X a) hn
  obtain ⟨ht,hd,hq⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp ht,hd,hq,fun V hv hw hp =>
    hmax V (mem_filter.mpr ⟨mem_powerset.mpr hv,hw,hp⟩)⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evBlockBranch (B : Finset ℕ) (s A : ℝ) (W J : ℕ) : Prop :=
  ∀ k : ℕ, ∀ S : Finset ℕ, epvWindow (evWidth W J (k+1)) S →
    ∀ X : ℕ → ℝ, (∀ a ∈ S, 0 ≤ X a) → ∀ M : ℝ, evShare (evWidth W J k) S X M →
    ∑ a ∈ S, s^(evGrade B W J a (k+1) - evGrade B W J a k)*X a ≤ A*M

lemma evBlockBranch_of (he : evBranch B s A) (J : ℕ) :
    ∀ᶠ W : ℕ in atTop, evBlockBranch B s A W J := by
  filter_upwards [he (2^J)] with W hw
  intro k
  exact hw _ _ (evWidth_ge W J k) (evWidth_mono W J (Nat.le_succ k))
    (evWidth_succ W J k).le

lemma evBlockBranch.initial (he : evBlockBranch B s A W J) (hw : 1 ≤ W)
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : epvWindow (evWidth W J 1) S)
    (hp : epvSeparated W S) : ∑ a ∈ S, evWeight B W J s δ 0 a ≤ A*17 := by
  apply (sum_le_sum (fun a _ => evWeight_zero hδ hδ' hs B W J a) (s:=S)).trans
  apply he 0 S hd (fun _ => 1) (by simp)
  intro T ht hd'
  rw [evWidth_zero] at hd'
  have hc : T.card ≤ 17 := by
    apply evSeparated_count hw (hp.subset ht)
    intro a ha b hb
    have := hd' a ha b hb
    omega
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (show (T.card:ℝ) ≤ 17 by exact_mod_cast hc)

def evCeiling (B S : Finset ℕ) (W J E : ℕ) (s δ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ T : Finset ℕ, T ⊆ S → epvWindow (evWidth W J (i+1)) T →
    (∀ a ∈ T, evLast B W J E a i = i) → ∑ a ∈ T, evWeight B W J s δ i a ≤ F i

lemma evCeiling.share {F : ℕ → ℝ} (hc : evCeiling B S W J E s δ F)
    (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (ht : T ⊆ S) (hh : ∀ a ∈ T, evLast B W J E a k = i) :
    evShare (evWidth W J (k+1)) T (evWeight B W J s δ i) (F i) := by
  intro V hv hd
  exact hc i V (hv.trans ht) (evLast_shrink he hw hJ hd (fun a ha => hh a (hv ha)))
    (fun a ha => evLast_back (hh a (hv ha)))

lemma evCeiling.step {F : ℕ → ℝ} (hc : evCeiling B S W J E s δ F)
    (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : evBlockBranch B s A W J) (ht : T ⊆ S) (hd : epvWindow (evWidth W J (k+2)) T)
    (hh : ∀ a ∈ T, evLast B W J E a (k+1) = k+1) :
    ∑ a ∈ T, evWeight B W J s δ (k+1) a ≤
      ∑ i ∈ range (k+1), evToll A δ E (k+1-i)*F i := by
  let f (a) := evLast B W J E a k
  have hf (a) (_ : a ∈ T) : f a ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (evLast_le _ _ _ _ _ _))
  rw [←sum_fiberwise_of_maps_to hf]
  apply Finset.sum_le_sum
  intro i _
  let V := T.filter (fun a => f a = i)
  have hv : V ⊆ T := filter_subset _ _
  have hx (a) (ha : a ∈ V) : f a = i := (mem_filter.mp ha).2
  have hy := hb (k+1) V (hd.subset hv) _ (fun a _ => (evWeight_pos hs hδ B W J i a).le)
    _ (hc.share he hw hJ (hv.trans ht) hx)
  rw [evToll,mul_comm A,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun a ha => evWeight_transfer hs hs' hδ hδ' (hx a ha) (hh a (hv ha))

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

lemma evCeiling.finish {F : ℕ → ℝ} (hc : evCeiling B S W J E s δ F)
    (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : epvWindow (evWidth W J (k+1)) S) :
    ∑ a ∈ S, (s*δ^2)^(evGrade B W J a (k+1)) ≤ ∑ i ∈ range (k+1), F i := by
  let f (a) := evLast B W J E a k
  have hf (a) (_ : a ∈ S) : f a ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (evLast_le _ _ _ _ _ _))
  rw [←sum_fiberwise_of_maps_to hf]
  apply Finset.sum_le_sum
  intro i hi
  let V := S.filter (fun a => f a = i)
  have hv : V ⊆ S := filter_subset _ _
  have hx (a) (ha : a ∈ V) : f a = i := (mem_filter.mp ha).2
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  apply (Finset.sum_le_sum (s:=V) (fun _ _ => evWeight_mono hs hs' hδ hδ' hi')).trans
  exact hc.share he hw hJ hv hx V Subset.rfl (hd.subset hv)

lemma evMarked_total (he : evWide B C) (hw : 1 ≤ W) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : evBlockBranch B s A W J) (ht : ∀ l, ∑ i ∈ range l, evToll A δ E (i+1) ≤ 1/2)
    (hd : epvWindow (evWidth W J (k+1)) S) (hp : epvSeparated W S) :
    ∑ a ∈ S, (s*δ^2)^(evGrade B W J a (k+1)) ≤ 34*A := by
  choose T hT using fun i => evMaximal_mass S (fun a => evLast B W J E a i = i)
    (evWidth W J (i+1)) (evWeight B W J s δ i)
  let F (i) := ∑ a ∈ T i, evWeight B W J s δ i a
  have hc : evCeiling B S W J E s δ F := fun i => (hT i).2.2.2
  have hf (i) : 0 ≤ F i := sum_nonneg fun a _ => (evWeight_pos hs hδ B W J i a).le
  have h₀ : F 0 ≤ A*17 := hb.initial hw hs hδ hδ' (hT 0).2.1 (hp.subset (hT 0).1)
  have h₁ (i) : F (i+1) ≤ ∑ j ∈ range (i+1), evToll A δ E (i+1-j)*F j :=
    hc.step he hw hJ hs hs' hδ hδ' hb (hT (i+1)).1 (hT (i+1)).2.1 (hT (i+1)).2.2.1
  apply (hc.finish he hw hJ hs hs' hδ hδ' hd).trans
  apply (evTriangle_sum F _ _ hf ht h₁).trans
  linarith only [h₀]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evFixed (B : Finset ℕ) (s : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ W : ℕ in atTop, ∀ h : ℕ, ∀ S : Finset ℕ,
    epvSeparated W S → epvWindow h S → ∑ a ∈ S, s^(evG B W a h) ≤ A

lemma evShare.total (hs : evShare w S X M) (hw : 1 ≤ w) (hK : 1 ≤ K)
    (hd : epvWindow (K*w) S) :
    ∑ a ∈ S, X a ≤ 3*K*M := by
  have hh : w ≤ K*w := by simpa using Nat.mul_le_mul_right w hK
  apply (hs.scale hw hh S Subset.rfl hd).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

lemma evWidth_next (hJ : 1 ≤ J) (hw : 1 ≤ W) (h : ℕ) :
    h < evWidth W J 1 ∨ ∃ k : ℕ, evWidth W J (k+1) ≤ h ∧ h < evWidth W J (k+2) := by
  by_cases hu : h < evWidth W J 1
  · exact Or.inl hu
  right
  have hf : ∃ k : ℕ, h < evWidth W J (k+2) := by
    refine ⟨h,lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    have hh : h ≤ (h+2)*J := by nlinarith
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans (by
      simpa only [one_mul,evWidth] using Nat.mul_le_mul_right (2^((h+2)*J))
        (show 1 ≤ 8*W by omega))
  refine ⟨Nat.find hf,?_,Nat.find_spec hf⟩
  rcases Nat.eq_zero_or_pos (Nat.find hf) with hh|hh
  · rw [hh]
    exact le_of_not_gt hu
  have hd := le_of_not_gt (Nat.find_min hf (show Nat.find hf-1 < Nat.find hf by omega))
  rwa [show Nat.find hf-1+2 = Nat.find hf+1 by omega] at hd

lemma evFixed_of (he : evWide B C) (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ)
    (hδ' : δ < 1) (ha : 1 ≤ A) (hb : evBranch B s A) :
    evFixed B (s*δ^2) := by
  obtain ⟨E,ht'⟩ := evToll_exists ha hδ hδ'
  obtain ⟨J,hJ,hj⟩ := evLong_exists C E
  let D : ℝ := 3*2^J*(34*A)
  have hd : 1 ≤ D := by
    unfold D
    nlinarith only [ha,one_le_pow₀ (n:=J) (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨D,hd,?_⟩
  filter_upwards [evBlockBranch_of hb J,eventually_ge_atTop 1] with W hf hw
  intro h S hp hS
  have h₀ : 0 < s*δ^2 := by positivity
  have h₁ : s*δ^2 ≤ 1 := (mul_le_of_le_one_right hs.le (pow_le_one₀ hδ.le hδ'.le)).trans hs'
  rcases evWidth_next hJ hw h with hh|⟨k,hl,hu⟩
  · have hh' : S.card ≤ 17*2^J := by
      apply evSeparated_count hw hp
      intro a ha b hb
      have hh'' := (hS a ha b hb).trans_lt hh
      rw [show (1:ℕ) = 0+1 by rfl,evWidth_succ,evWidth_zero] at hh''
      linarith only [hh'',show 0 ≤ W*2^J by positivity]
    apply (sum_le_card_nsmul S _ 1 (fun _ _ => pow_le_one₀ h₀.le h₁)).trans
    rw [nsmul_eq_mul,mul_one]
    apply (Nat.cast_le.mpr hh').trans
    push_cast
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)^J by positivity),
      show 0 ≤ (2:ℝ)^J by positivity]
  have hw' : 1 ≤ evWidth W J (k+1) := (show 1 ≤ 8*W by omega).trans (evWidth_ge _ _ _)
  have hq : evShare (evWidth W J (k+1)) S (fun a => (s*δ^2)^(evG B W a h)) (34*A) := by
    intro T ht hd
    apply le_trans _ (evMarked_total he hw hj hs hs' hδ hδ'.le hf ht' hd (hp.subset ht))
    exact Finset.sum_le_sum (fun a _ => pow_le_pow_of_le_one h₀.le h₁ (evG_mono B W a hl))
  have hd' : epvWindow (2^J*evWidth W J (k+1)) S := by
    rw [←evWidth_succ]
    exact hS.mono hu.le
  simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using hq.total hw' (Nat.two_pow_pos J) hd'

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

lemma evTriple_idx (hD : 1 ≤ D)
    (hi : i ≤ D*(Nat.log 2 (j+3)+1)) (hj : j ≤ D*(Nat.log 2 (k+3)+1))
    (hk : k < 2^(i+1)) : i ≤ 8*D^3 := by
  have hh : k+3 < 2^(i+1+2) := by
    rw [pow_add _ _ 2]
    omega
  have hj' : j+3 ≤ D*(i+6) := by
    have hh' := Nat.log_lt_of_lt_pow (by omega) hh
    have hu : Nat.log 2 (k+3)+1 ≤ i+3 := by omega
    have := hj.trans (Nat.mul_le_mul_left D hu)
    nlinarith
  have hh' : i^2 ≤ 4*D^3*(i+6) := by
    apply (Nat.pow_le_pow_left hi 2).trans
    rw [mul_pow]
    have h₀ := (evLog_square (n:=j+3) (by omega)).trans (Nat.mul_le_mul_left 4 hj')
    exact (Nat.mul_le_mul_left (D^2) h₀).trans (le_of_eq (by ring))
  by_cases hu : i < 6
  · have := Nat.pow_le_pow_left hD 3
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < i by omega)
  rw [←pow_two]
  exact hh'.trans ((Nat.mul_le_mul_left (4*D^3) (show i+6 ≤ 2*i by omega)).trans
    (le_of_eq (by ring)))

lemma evPairCount_aux (hs : ∀ i ∈ S, ∀ j ∈ S, i+2 ≤ j → False) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := S.min' h
  have ha : a ∈ S := S.min'_mem h
  have hsub : S ⊆ Icc a (a+1) := by
    intro b hb
    exact mem_Icc.mpr ⟨S.min'_le _ hb,by have : ¬ a+2 ≤ b := hs a ha b hb; omega⟩
  apply (Finset.card_le_card hsub).trans
  rw [Nat.card_Icc]
  omega

lemma evTriple_count_aux
    (hs : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i+2 ≤ j → j+2 ≤ k → False) :
    S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := S.min' h
  have ha : a ∈ S := S.min'_mem h
  rw [←card_filter_add_card_filter_not (s:=S) (p:=fun b => a+2 ≤ b)]
  apply Nat.add_le_add (show _ ≤ 2 from ?_) (show _ ≤ 2 from ?_)
  · apply evPairCount_aux
    intro b hb c hc
    exact hs a ha b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 (mem_filter.mp hb).2
  apply evPairCount_aux
  intro b hb c hc
  have hu : a ≤ b := S.min'_le _ (mem_filter.mp hb).1
  have := (mem_filter.mp hc).2
  omega

lemma evTriple_count (hD : 1 ≤ D)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i+2 ≤ j → i ≤ D*(Nat.log 2 (j+3)+1) ∧ j < 2^(i+1)) :
    S.card ≤ 8*D^3+5 := by
  let L := 8*D^3
  have hu : (S.filter (fun i => L < i)).card ≤ 4 := by
    apply evTriple_count_aux
    intro i hi j hj k hk hij hjk
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have hj' := (mem_filter.mp hj).1
    have hk' := (mem_filter.mp hk).1
    exact hi'.not_ge (evTriple_idx hD (hs i hi j hj' hij).1 (hs j hj' k hk' hjk).1
      (hs i hi k hk' (by omega)).2)
  have hl : (S.filter (fun i => ¬L < i)).card ≤ L+1 := by
    rw [←card_range (L+1)]
    apply Finset.card_le_card
    intro i hi
    exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
  have := card_filter_add_card_filter_not (s:=S) (p:=fun i => L < i)
  unfold L at *
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k x y z g : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evDyad (w z : ℕ) := Nat.log 2 (z/w)

lemma evDyad_lower (hw : 1 ≤ w) (hz : w ≤ z) (hi : evDyad w z = i) :
    w*2^i ≤ z := by
  rw [←hi,mul_comm]
  apply (Nat.le_div_iff_mul_le hw).mp
  have hh : 1 ≤ z/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hz)
  exact Nat.pow_log_le_self _ (by omega)

lemma evDyad_upper (hw : 1 ≤ w) (hi : evDyad w z = i) :
    z < w*2^(i+1) := by
  rw [←hi,mul_comm]
  exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

lemma evDyad_pair (he : evWide B C) (hw : 1 ≤ W)
    (ha : 8*W ≤ x-a) (hb : 8*W ≤ x-b)
    (hi : evDyad (8*W) (x-b) = i) (hj : evDyad (8*W) (x-a) = j) (hij : i+2 ≤ j)
    (hga : evG B W a (x-a) = g) (hgb : evG B W b (x-b) = g) :
    i ≤ ((C+4)*(2*g+1))*(Nat.log 2 (j+3)+1) := by
  have hw' : 1 ≤ 8*W := by omega
  have hl := evDyad_lower hw' hb hi
  have hu := evDyad_upper hw' hi
  have hl' := evDyad_lower hw' ha hj
  have hu' := evDyad_upper hw' hj
  have hh : 8*W*2^(i+2) ≤ x-a :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)).trans hl'
  rw [pow_add _ _ 2,←mul_assoc] at hh
  rw [pow_succ,←mul_assoc] at hu
  have h₀ : 8*W*2^i ≤ b-a := by omega
  have h₁ : b-a ≤ 8*W*2^(j+1) := by omega
  have hs := evG_pair he le_rfl hw' h₀ h₁
  have h₂ := (evG_mono B W a (show 8*W*2^i ≤ x-a by omega)).trans hga.le
  have h₃ := (evG_mono B W b hl).trans hgb.le
  apply hs.trans
  rw [mul_right_comm (C+4),evCost,show j+1+2=j+3 by omega]
  exact Nat.mul_le_mul_left _ (by omega)

lemma evDyad_count (he : evWide B C) (hw : 1 ≤ W) (hh : 2 ≤ h)
    (hd : ∀ a ∈ S, 8*W*Nat.log 2 h < x-a ∧ x-a ≤ 8*W*h)
    (hg : ∀ a ∈ S, evG B W a (x-a) = g) :
    (S.image (fun a => evDyad (8*W) (x-a))).card ≤ 8*((C+4)*(2*g+1))^3+5 := by
  have hw' : 1 ≤ 8*W := by omega
  have hh' : 1 ≤ Nat.log 2 h :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hh)
  have hl (a) (ha : a ∈ S) : 8*W ≤ x-a :=
    (by simpa using Nat.mul_le_mul_left (8*W) hh' : 8*W ≤ 8*W*Nat.log 2 h).trans (hd a ha).1.le
  apply evTriple_count (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  intro i hi j hj hij
  obtain ⟨b,hb,hi⟩ := mem_image.mp hi
  obtain ⟨a,ha,hj⟩ := mem_image.mp hj
  refine ⟨evDyad_pair he hw (hl a ha) (hl b hb) hi hj hij (hg _ ha) (hg _ hb),?_⟩
  have hu := (evDyad_lower hw' (hl a ha) hj).trans (hd a ha).2
  have hh₁ := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : h ≠ 0)).mpr
    (Nat.le_of_mul_le_mul_left hu hw')
  have hh₂ := Nat.lt_of_mul_lt_mul_left ((hd b hb).1.trans (evDyad_upper hw' hi))
  exact hh₁.trans_lt hh₂

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k x y z g : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

noncomputable def evSeries (A δ : ℝ) (C g : ℕ) :=
  ((8*((C:ℝ)+4)^3*(2*g+1)^3+5)*A)*δ^g

lemma evSeries_summable (A : ℝ) (C : ℕ) (hδ : 0 < δ) (hδ' : δ < 1) :
    Summable (evSeries A δ C) := by
  let D := 8*((C:ℝ)+4)^3
  have hd : ‖δ‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hδ]; exact hδ'
  have hh (i : ℕ) := summable_pow_mul_geometric_of_norm_lt_one i hd
  apply ((((hh 3).mul_left (8*D*A)).add ((hh 2).mul_left (12*D*A))).add
    (((hh 1).mul_left (6*D*A)).add ((hh 0).mul_left ((D+5)*A)))).congr
  intro i
  simp only [evSeries,D]
  ring

def evFixedAt (B : Finset ℕ) (s A : ℝ) (W : ℕ) : Prop :=
  ∀ h : ℕ, ∀ S : Finset ℕ, epvSeparated W S → epvWindow h S →
    ∑ a ∈ S, s^(evG B W a h) ≤ A

lemma evBand_sum (hf : evFixedAt B s A W) (hs : 0 < s) (hs' : s ≤ 1) (hw : 1 ≤ W)
    (hp : epvSeparated W S) (hx : ∀ a ∈ S, 8*W ≤ x-a)
    (hj : ∀ a ∈ S, evDyad (8*W) (x-a) = j) :
    ∑ a ∈ S, s^(evG B W a (x-a)) ≤ A := by
  have hw' : 1 ≤ 8*W := by omega
  have hl (a) (ha : a ∈ S) := evDyad_lower hw' (hx a ha) (hj a ha)
  have hu (a) (ha : a ∈ S) : x-a < 8*W*2^j*2 := by
    rw [mul_assoc (8*W),←pow_succ]
    exact evDyad_upper hw' (hj a ha)
  apply le_trans _ (hf (8*W*2^j) S hp ?_)
  · exact sum_le_sum fun a ha =>
      pow_le_pow_of_le_one hs.le hs' (evG_mono B W a (hl a ha))
  intro a ha b hb
  have := hx b hb
  have := hl b hb
  have := hu a ha
  omega

lemma evUpper_grade (he : evWide B C) (hf : evFixedAt B s A W)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (ha : 1 ≤ A)
    (hw : 1 ≤ W) (hh : 2 ≤ h) (hp : epvSeparated W S)
    (hd : ∀ a ∈ S, 8*W*Nat.log 2 h < x-a ∧ x-a ≤ 8*W*h)
    (hg : ∀ a ∈ S, evG B W a (x-a) = g) :
    ∑ a ∈ S, (s*δ)^(evG B W a (x-a)) ≤ evSeries A δ C g := by
  let f (a : ℕ) := evDyad (8*W) (x-a)
  have hh' : 1 ≤ Nat.log 2 h :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hh)
  have hl (a) (ha : a ∈ S) : 8*W ≤ x-a :=
    (by simpa using Nat.mul_le_mul_left (8*W) hh' : 8*W ≤ 8*W*Nat.log 2 h).trans (hd a ha).1.le
  have hn : (S.image f).card ≤ 8*((C+4)*(2*g+1))^3+5 := evDyad_count he hw hh hd hg
  have hm : ∑ a ∈ S, s^(evG B W a (x-a)) ≤ (S.image f).card*A := by
    have hu (a) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem f ha
    rw [←sum_fiberwise_of_maps_to hu,←nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    exact evBand_sum hf hs hs' hw (hp.subset (filter_subset _ _))
      (fun a ha => hl a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)
  have hA : 0 ≤ A := by linarith
  calc ∑ a ∈ S, (s*δ)^(evG B W a (x-a))
    _ = (∑ a ∈ S, s^(evG B W a (x-a)))*δ^g := by
      rw [sum_mul]
      exact sum_congr rfl fun a ha => by rw [mul_pow,hg a ha]
    _ ≤ ((8*((C+4)*(2*g+1))^3+5:ℕ):ℝ)*A*δ^g :=
      mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hn) hA)) (by positivity)
    _ = evSeries A δ C g := by unfold evSeries; push_cast; ring

lemma evUpper_sum (he : evWide B C) (hf : evFixedAt B s A W)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1) (ha : 1 ≤ A)
    (hw : 1 ≤ W) (hh : 2 ≤ h) (hp : epvSeparated W S)
    (hd : ∀ a ∈ S, 8*W*Nat.log 2 h < x-a ∧ x-a ≤ 8*W*h) :
    ∑ a ∈ S, (s*δ)^(evG B W a (x-a)) ≤ ∑' g, evSeries A δ C g := by
  let f (a : ℕ) := evG B W a (x-a)
  have hu (a) (ha : a ∈ S) : f a ∈ S.image f := mem_image_of_mem f ha
  rw [←sum_fiberwise_of_maps_to hu]
  apply le_trans _ ((evSeries_summable A C hδ hδ').sum_le_tsum (S.image f) (by
    intro g _
    unfold evSeries
    positivity))
  apply sum_le_sum
  intro g _
  exact evUpper_grade he hf hs hs' hδ ha hw hh (hp.subset (filter_subset _ _))
    (fun a ha => hd a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k x y z g : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evVary (B : Finset ℕ) (s : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ W : ℕ in atTop, ∀ h x : ℕ, ∀ S : Finset ℕ,
    epvSeparated W S → (∀ a ∈ S, a ≤ x ∧ x-a ≤ h) →
    ∑ a ∈ S, s^(evG B W a (x-a)) ≤ A * epvIter h

lemma evVary_aux (he : evWide B C) (hf : evFixedAt B s A W)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1) (ha : 1 ≤ A)
    (hm : 17 ≤ M) (hm' : ∑' g, evSeries A δ C g ≤ M)
    (hw : 1 ≤ W) (hp : epvSeparated W S)
    (hd : ∀ a ∈ S, a ≤ x ∧ x-a ≤ 8*W*h) :
    ∑ a ∈ S, (s*δ)^(evG B W a (x-a)) ≤ M * epvIter h := by
  induction h using Nat.strong_induction_on generalizing S with
  | ind h ih =>
    rw [epvIter]
    split
    next hh =>
      let P (a : ℕ) := x-a ≤ 8*W*Nat.log 2 h
      rw [←sum_filter_add_sum_filter_not S P,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      apply add_le_add
      · exact ih (Nat.log 2 h) (Nat.log_lt_self 2 (by omega)) (hp.subset (filter_subset _ _))
          (fun a ha => ⟨(hd a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
      apply le_trans _ hm'
      exact evUpper_sum he hf hs hs' hδ hδ' ha hw hh (hp.subset (filter_subset _ _))
        (fun a ha => ⟨lt_of_not_ge (mem_filter.mp ha).2,(hd a (mem_filter.mp ha).1).2⟩)
    next hh =>
      have hc : S.card ≤ 17 := by
        apply evSeparated_count hw hp
        intro a ha b hb
        have h₀ : 8*W*h ≤ 8*W := by
          simpa using Nat.mul_le_mul_left (8*W) (show h ≤ 1 by omega)
        have := (hd a ha).2
        have := (hd b hb).1
        omega
      have hh' : s*δ ≤ 1 := by nlinarith
      rw [Nat.cast_one,mul_one]
      apply (sum_le_card_nsmul S _ 1 (fun _ _ => pow_le_one₀ (by positivity) hh')).trans
      rw [nsmul_eq_mul,mul_one]
      exact (show (S.card:ℝ) ≤ 17 by exact_mod_cast hc).trans hm

lemma evVary_of (he : evWide B C) (hf : evFixed B s)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    evVary B (s*δ) := by
  obtain ⟨A,ha,hA⟩ := hf
  let M := max 17 (∑' g, evSeries A δ C g)
  have hm : 17 ≤ M := le_max_left _ _
  refine ⟨M,by linarith,?_⟩
  filter_upwards [hA,eventually_ge_atTop 1] with W hf hw
  intro h x S hp hd
  apply evVary_aux he hf hs hs' hδ hδ' ha hm (le_max_right _ _) hw hp
  intro a ha
  exact ⟨(hd a ha).1,(hd a ha).2.trans (by
    simpa using Nat.mul_le_mul_right h (show 1 ≤ 8*W by omega))⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

open Topology

lemma evChoose_left {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 < A) (hs : s < f A) :
    ∃ x : ℝ, 0 < x ∧ x < A ∧ s < f x := by
  have hh : ∀ᶠ x in 𝓝[<] A, x < A := self_mem_nhdsWithin
  have hu := (hf.continuousAt.tendsto.eventually (eventually_gt_nhds hs)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Iio A))
  exact (((eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds).and (hh.and hu)).exists

lemma evGeom_choose (hr : 1 < ρ) (hs : 0 < s) (hs' : s*ρ < 1) :
    ∃ p q : ℕ, 1 ≤ q ∧ ρ^p ≤ 2^q ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ s^p ≤ θ^q := by
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hs'
  have he : ∃ q : ℕ, ρ^p < 2^q :=
    pow_unbounded_of_one_lt _ (by norm_num)
  let q := Nat.find he
  have hq : ρ^p < 2^q := Nat.find_spec he
  have hq' : 1 ≤ q := by
    by_contra! h
    rw [show q=0 by omega,pow_zero] at hq
    exact hq.not_ge (one_le_pow₀ hr.le)
  have hh : (2:ℝ)^(q-1) ≤ ρ^p := le_of_not_gt (Nat.find_min he
    (show q-1 < q by omega))
  have hh' : s^p < ((1:ℝ)/2)^q := by
    rw [div_pow,one_pow,lt_div_iff₀ (by positivity)]
    rw [show (2:ℝ)^q = 2^(q-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hq']]
    rw [mul_pow] at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hh (show 0 ≤ s^p by positivity)]
  obtain ⟨θ,hθ,hθ',hθ''⟩ := evChoose_left (f:=fun x => x^q)
    (by fun_prop) (by norm_num) hh'
  exact ⟨p,q,hq',hq.le,θ,hθ,hθ',hθ''.le⟩

lemma evGeom_step (hr : 1 < ρ)
    (hu : ∀ i ≥ w, i < U i ∧ (U i:ℝ) ≤ ρ*i ∧ evAt B a i (U i))
    (hw : 8*W ≤ w) (p : ℕ) :
    ∃ v : ℕ, w ≤ v ∧ (v:ℝ) ≤ ρ^p*w ∧ evG B W a w+p ≤ evG B W a v := by
  induction p with
  | zero => exact ⟨w,le_rfl,by simp,by simp⟩
  | succ p ih =>
    obtain ⟨v,hv,hv',hg⟩ := ih
    obtain ⟨h₁,h₂,h₃⟩ := hu v (by omega)
    refine ⟨U v,hv.trans h₁.le,h₂.trans ?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hv' (by linarith)
    exact Nat.add_le_add_right hg 1 |>.trans (evG_step (hw.trans hv) h₁ h₃)

lemma evGeom_progress (hr : 1 < ρ)
    (hu : ∀ i ≥ w, i < U i ∧ (U i:ℝ) ≤ ρ*i ∧ evAt B a i (U i))
    (hw : 8*W ≤ w) (hp : ρ^p ≤ 2^q) :
    evG B W a w+p ≤ evG B W a (2^q*w) := by
  obtain ⟨v,_,hv,hg⟩ := evGeom_step hr hu hw p
  apply hg.trans
  apply evG_mono
  exact_mod_cast hv.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg w))

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ}

def evRemote (B : Finset ℕ) (s δ : ℝ) : Prop :=
  ∃ θ M : ℝ, 0 < θ ∧ θ < 1/2 ∧ 1 ≤ M ∧ ∀ᶠ W : ℕ in atTop,
  ∀ a N j : ℕ, W ≤ N → a ≤ N →
    s^(evG B W a (2^j*N)) ≤ M*θ^j*δ^(evG B W a N)

lemma evRemote_aux {N : ℕ} (hr : 1 < ρ) (hs : 0 < s) (hs' : s ≤ 1) (hδ : s ≤ δ)
    (hu : ∀ i ≥ 16*N, i < U i ∧ (U i:ℝ) ≤ ρ*i ∧ evAt B a i (U i))
    (hw : W ≤ N) (hq : 1 ≤ q) (hp : ρ^p ≤ 2^q)
    (ht : 0 < θ) (ht' : θ ≤ 1) (he : s^p ≤ θ^q) (j : ℕ) :
    s^(evG B W a (2^j*N)) ≤ (θ^(q+4))⁻¹*θ^j*δ^(evG B W a N) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hδ' := hs.trans_le hδ
    by_cases hj : j < q+4
    · have h₀ : N ≤ 2^j*N := by simpa using Nat.mul_le_mul_right N (Nat.two_pow_pos j)
      have h₁ : 1 ≤ (θ^(q+4))⁻¹*θ^j := by
        rw [←div_eq_inv_mul,one_le_div (by positivity)]
        exact pow_le_pow_of_le_one ht.le ht' hj.le
      exact (pow_le_pow_of_le_one hs.le hs' (evG_mono B W a h₀)).trans
        ((pow_le_pow_left₀ hs.le hδ _).trans (le_mul_of_one_le_left (by positivity) h₁))
    let i := j-q
    have hi : i < j := by unfold i; omega
    have hj' : j = q+i := by unfold i; omega
    have h₀ : 16*N ≤ 2^i*N :=
      Nat.mul_le_mul_right _ (show 2^4 ≤ 2^i from Nat.pow_le_pow_right (by decide)
        (by unfold i; omega))
    have h₁ := evGeom_progress (B:=B) (W:=W) (a:=a) (w:=2^i*N) (U:=U)
      hr (fun l hl => hu l (by omega)) ((show 8*W ≤ 16*N by omega).trans h₀) hp
    rw [hj',pow_add,mul_assoc,pow_add]
    apply (pow_le_pow_of_le_one hs.le hs' h₁).trans
    rw [pow_add]
    apply (mul_le_mul (ih i hi) he (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)

lemma evRemote_of (hr : evRoutine B U ρ L) (hs : 0 < s) (hs' : s*ρ < 1)
    (hδ : s ≤ δ) : evRemote B s δ := by
  obtain ⟨p,q,hq,hp,θ,ht,ht',he⟩ := evGeom_choose hr.pos hs hs'
  have ht₁ : θ ≤ 1 := by linarith
  have hm : 1 ≤ (θ^(q+4))⁻¹ := by
    rw [one_le_inv₀ (by positivity)]
    exact pow_le_one₀ ht.le ht₁
  refine ⟨θ,(θ^(q+4))⁻¹,ht,ht',hm,?_⟩
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hr.ratio.and hr.large)
  filter_upwards [eventually_ge_atTop D] with W hW
  intro a N j hw ha
  apply evRemote_aux (U:=U) hr.pos hs (by nlinarith only [hs',hs,hr.pos]) hδ _
    hw hq hp ht ht₁ he
  intro i hi
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hD i (by omega)
  exact ⟨h₁,h₂,h₃ a (by omega)⟩

end
end
