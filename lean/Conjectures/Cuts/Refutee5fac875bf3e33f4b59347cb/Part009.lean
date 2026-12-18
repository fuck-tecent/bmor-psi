import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part008

section
open Finset
open scoped Classical BigOperators

noncomputable def sqMPopulation (R V : ℝ) : ℝ := R/(12*V) + 1/R^5000

lemma sqMPopulationMono {R W V : ℝ} (hr : 0 ≤ R) (hw : 0 < W) (h : W ≤ V) :
    sqMPopulation R V ≤ sqMPopulation R W := by
  unfold sqMPopulation
  gcongr

lemma sqMPopulationSmall {R V : ℝ} (hr : 1000 ≤ R) (hv : 0 < V) (hu : V ≤ R^1004) :
    sqMPopulation R V ≤ (R/V)/3 := by
  have hr' : 1 ≤ R := by linarith
  have h1 : 4*V ≤ R^5000*R := by
    refine le_trans (mul_le_mul (by linarith : 4 ≤ R) hu hv.le (by positivity)) ?_
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr' (by decide)) (by linarith)
  have he : 1/R^5000 ≤ R/(4*V) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul,mul_comm R])
  unfold sqMPopulation
  refine (add_le_add_right he (R/(12*V))).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma sqMPopulationVol {R V : ℝ} {a : ℕ} (hr : 1000 ≤ R) (hv : 0 < V) (ha : a+2 ≤ 1004)
    (hp : 1/R^a ≤ sqMPopulation R V) :
    V ≤ R^(a+2) := by
  have hr' : 1 ≤ R := by linarith
  by_contra! h
  have hh := hp.trans ((sqMPopulationMono (by linarith) (by positivity) h.le).trans
    (sqMPopulationSmall hr (by positivity) (pow_le_pow_right₀ hr' ha)))
  rw [pow_add] at hh
  field_simp at hh
  linarith

variable {Ω I D G : Type} [Fintype I] [Fintype D] [Fintype Ω] [AddCommGroup G]
  [DecidableEq G] {K R n u i j W : ℕ} {v : Ω → D → ℤ} {l : Ω → ℕ} {B δ : ℝ}
  {x : I → Ω} {T : Finset I} {P : SqTrLaw}

def sqMLayerBound (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle) (b : P.ι → G)
    (l : Ω → ℕ) (s : G) (i j R W : ℕ) (δ r : ℝ) : Prop :=
  ∀ k ≤ 1100, ∀ h : Fin k → P.ι, (∀ t, h t ∈ P.good) →
    r * SqPrProb (sqMLayerEvent l i j (f ∘ h) (2*δ)) ≤
      sqMPopulation R (sqMVol (b ∘ h) s (R^380) W)

lemma sqMLayerMax {a : ℕ} {r : ℝ} {s : G}
    {f : P.ι → Ω → UnitAddCircle} {b : P.ι → G} (hr : 1000 ≤ (R:ℝ))
    (h : sqMObserved v l x T K R n u B δ)
    (hi : i ≤ K) (hj : j ≤ K) (he : u ≤ (sqMIndex T (l ∘ x) i j).card)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T B (f t))
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (ha : a+2 ≤ 1004) (hr' : 0 ≤ r) (hh : 1/(R:ℝ)^a ≤ r*(1/(R:ℝ)^1002))
    (hb : sqMLayerBound P f b l s i j R W δ r) :
    sqMMax P b s W R ((R:ℝ)^(a+2)) := by
  intro k hk c hc
  choose z hz heq using fun t => mem_image.mp (hc t)
  have hcz : c = b ∘ z := by funext t; exact (heq t).symm
  rw [hcz]
  have hw := sqMObservedCluster (f:=f ∘ z) h hi hj he hk (fun t => hf _ (hz t))
  exact sqMPopulationVol hr (lt_of_lt_of_le zero_lt_one (sqMVolMin _ _ _ _ ht)) ha
    (hh.trans ((mul_le_mul_of_nonneg_left hw hr').trans (hb k hk z hz)))

end



section
open Finset
open scoped Classical BigOperators

variable {Ω I D G : Type} [Fintype I] [Fintype D] [Fintype Ω] [AddCommGroup G]
  [DecidableEq G] {K R n u i j W : ℕ} {v : Ω → D → ℤ} {l : Ω → ℕ} {B δ : ℝ}
  {x : I → Ω} {T : Finset I} {P : SqTrLaw}

lemma sqMLinearSub {f g : Ω → UnitAddCircle} (hf : sqMLinear v f) (hg : sqMLinear v g) :
    sqMLinear v (f-g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a-b, fun w => ?_⟩
  simp only [Pi.sub_apply, ← ha, ← hb, sqMTestPhase, smul_sub, sum_sub_distrib]

lemma sqMPhaseDiff {f g : Ω → UnitAddCircle}
    (hf : sqMObservedPhase v x T (B/2) f) (hg : sqMObservedPhase v x T (B/2) g) :
    sqMObservedPhase v x T B (f-g) := by
  refine ⟨sqMLinearSub hf.1 hg.1, ?_⟩
  calc
    _ ≤ ∑ t ∈ T, (‖f (x t)‖ + ‖g (x t)‖) := sum_le_sum fun t _ => norm_sub_le _ _
    _ ≤ B := by rw [sum_add_distrib]; linarith [hf.2,hg.2]

lemma sqMPhaseBudget {f : Ω → UnitAddCircle} (h : sqMObservedPhase v x T (B/2) f)
    (hb : 0 ≤ B) : sqMObservedPhase v x T B f :=
  ⟨h.1,h.2.trans (by linarith)⟩

lemma sqMStopTuple {b : P.ι → G} {s : G} {V : ℝ} (h : sqMStop P b s W R V) :
    ∃ k < 1100, ∃ z : Fin k → P.ι, (∀ t, z t ∈ P.good) ∧
        V = sqMVol (b ∘ z) s (R^380) W := by
  obtain ⟨_,_,k,hk,a,hslow,rfl⟩ := h
  choose z hz heq using fun t => mem_image.mp (hslow.1 t)
  exact ⟨k,hk,z,hz,by rw [show b ∘ z = a from funext heq]⟩

def sqMJointEvent (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    {k : ℕ} (z : Fin k → P.ι) (l : Ω → ℕ) (i j : ℕ) (r t : P.ι)
    (ε : ℝ) (w : Ω) : Prop :=
  sqMLayerEvent l i j (f ∘ z) ε w ∧ ‖f r w - f t w‖ ≤ ε

lemma sqMObservedJoint {f : P.ι → Ω → UnitAddCircle}
    (h : sqMObserved v l x T K R n u B δ)
    (hi : i ≤ K) (hj : j ≤ K) (he : u ≤ (sqMIndex T (l ∘ x) i j).card)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T (B/2) (f t))
    {k : ℕ} {z : Fin k → P.ι} (hk : k ≤ 1100) (hz : ∀ t, z t ∈ P.good)
    {r t : P.ι} (hr : r ∈ P.good) (ht : t ∈ P.good) :
    1/(R:ℝ)^1002 ≤ SqPrProb (sqMJointEvent P f z l i j r t (2*δ)) := by
  exact sqMObservedAux (f:=f ∘ z) h hi hj he hk
    (fun p => sqMPhaseBudget (hf _ (hz p)) h.nonneg)
    (sqMObservedSub (sqMIndexSub _ _ _ _) (sqMPhaseDiff (hf _ hr) (hf _ ht)))

end



section
open Finset
open scoped Classical BigOperators

noncomputable def sqMZ {n : ℕ} (i : Fin n) : ℝ := 1 + (i.val:ℝ) / n

lemma sqMZBound {n : ℕ} (i : Fin n) : 1 ≤ sqMZ i ∧ sqMZ i ≤ 2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hf : (i.val:ℝ)/n < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)
  unfold sqMZ
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma sqMWindowDiameter {n : ℕ} {a d y : ℝ} {i j : Fin n}
    (hi : |a*sqMZ i+d| ≤ y) (hj : |a*sqMZ j+d| ≤ y) (hji : j ≤ i) :
    |a| * (i.val:ℝ) ≤ |a| * j.val + 2*y*n := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hh : |a*sqMZ i+d - (a*sqMZ j+d)| ≤ 2*y :=
    (abs_sub _ _).trans (by linarith)
  have he : a*sqMZ i+d - (a*sqMZ j+d) = a*((i.val:ℝ)-j.val)/n := by
    unfold sqMZ
    ring
  have hp : (j.val:ℝ) ≤ i.val := by exact_mod_cast (show j.val ≤ i.val from hji)
  rw [he,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ (by positivity)] at hh
  linarith

lemma sqMWindowInterval {n : ℕ} (hn : 0 < n) {a d y δ : ℝ}
    (ha : 0 < |a|) (hy : 0 < y)
    (hd : δ ≤ 1) (hd' : |a| * δ ≤ y) (he : |a| ≤ y*n) :
    ∃ i j : Fin n, (∀ l, |a*sqMZ l+d| ≤ y → i ≤ l ∧ l ≤ j) ∧
        δ*n ≤ ((Icc i j).card:ℝ) ∧ |a| * (Icc i j).card ≤ 3*y*n := by
  let T := univ.filter (fun l : Fin n => |a*sqMZ l+d| ≤ y)
  let r := 2*y*n/|a|
  have hr : 0 < r := by dsimp [r]; positivity
  let k := min n (⌊r⌋₊+1)
  have hk : 0 < k := lt_min hn (by omega)
  have hk' : k ≤ n := min_le_left _ _
  have hlo : δ*n ≤ k := by
    unfold k
    rw [Nat.cast_min]
    apply le_min
    · simpa using mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)
    · rw [Nat.cast_add,Nat.cast_one]
      refine le_trans ?_ (Nat.lt_floor_add_one r).le
      apply (le_div_iff₀ ha).mpr
      have := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) n)
      linarith [show 0 < y*n by positivity]
  have hhi : |a| * (k:ℝ) ≤ 3*y*n := by
    have hh : (k:ℝ) ≤ r+1 := by
      exact (Nat.cast_le.mpr (min_le_right n (⌊r⌋₊+1))).trans (by
        rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left (Nat.floor_le hr.le) _)
    have hmul := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_add,mul_one,show |a| * r = 2*y*n from mul_div_cancel₀ _ ha.ne'] at hmul
    linarith
  have hspan : ∃ m : ℕ, ∀ l ∈ T, m ≤ l.val ∧ l.val < m+k := by
    rcases T.eq_empty_or_nonempty with h|h
    · exact ⟨0,fun _ h' => (by simp [h] at h')⟩
    let j := T.min' h
    have hj : j ∈ T := min'_mem _ _
    refine ⟨j.val,?_⟩
    intro l hl
    have hle : j ≤ l := min'_le T _ hl
    have hh := sqMWindowDiameter (mem_filter.mp hl).2 (mem_filter.mp hj).2 hle
    have hsub : ((l.val-j.val:ℕ):ℝ) ≤ r := by
      rw [Nat.cast_sub (show j.val ≤ l.val from hle)]
      apply (le_div_iff₀ ha).mpr
      linarith
    have h1 := Nat.le_floor hsub
    have h2 := l.isLt
    refine ⟨hle,?_⟩
    unfold k
    omega
  obtain ⟨m,hm⟩ := hspan
  let i : Fin n := ⟨min m (n-k),by omega⟩
  let j : Fin n := ⟨min m (n-k)+k-1, by omega⟩
  have hcard : (Icc i j).card = k := by rw [Fin.card_Icc]; dsimp [i,j]; omega
  refine ⟨i,j,?_,by rwa [hcard],by rwa [hcard]⟩
  intro l hl
  obtain ⟨h1,h2⟩ := hm l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  change min m (n-k) ≤ l.val ∧ l.val ≤ min m (n-k)+k-1
  omega
end



section

lemma sqMNoWrap {x y : ℝ} (hx : |x| ≤ 7/8) (hy : y < 1/8)
    (h : ‖(x : UnitAddCircle)‖ ≤ y) : |x| ≤ y := by
  obtain ⟨z,hz,hz'⟩ := SqTr_center (x:UnitAddCircle)
  have he : (((x-z:ℝ)):UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,hz,sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hm
  have hh : |(m:ℝ)| < 1 := by rw [hm]; linarith [abs_sub x z]
  have hi : |m| < 1 := by exact_mod_cast hh
  rw [show m=0 by rw [abs_lt] at hi; omega, Int.cast_zero] at hm
  rwa [sub_eq_zero.mp hm.symm,hz']

lemma sqMNoWrapPair {z : UnitAddCircle} {d ψ ρ : ℝ} (he : |d| = ‖z‖)
    (hz : (d:UnitAddCircle) = z) (hp : |ψ| ≤ 1/16) (hr : ρ < 1/8)
    (h : ‖z + (ψ:UnitAddCircle)‖ ≤ ρ) : |d+ψ| ≤ ρ := by
  have hd : |d| ≤ 1/2 := by rw [he]; simpa using AddCircle.norm_le_half_period 1 (x:=z) one_ne_zero
  apply sqMNoWrap ((abs_add_le _ _).trans (by linarith)) hr
  rwa [AddCircle.coe_add,hz]

lemma sqMNoWrapHeavy {z : UnitAddCircle} {a s d ψ ρ : ℝ} (he : |d| = ‖z‖)
    (hz : (d:UnitAddCircle) = z) (ha : |a| ≤ 1/8) (hs : |s| ≤ 2)
    (hp : |ψ| ≤ 1/16) (hr : ρ < 1/8)
    (h : ‖((a*s:ℝ):UnitAddCircle) + z + (ψ:UnitAddCircle)‖ ≤ ρ) :
    |a*s+d+ψ| ≤ ρ := by
  have hd : |d| ≤ 1/2 := by rw [he]; simpa using AddCircle.norm_le_half_period 1 (x:=z) one_ne_zero
  have hx : |a*s| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul ha hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply sqMNoWrap ((abs_add_le _ _).trans (by linarith [abs_add_le (a*s) d])) hr
  rwa [AddCircle.coe_add, AddCircle.coe_add,hz]
end




section
open Finset
open scoped Classical BigOperators

variable {Ω : Type} [Fintype Ω]

noncomputable def sqMSecond (C : Ω → Prop) (ψ : Ω → ℝ) : ℝ :=
  𝔼 x, if C x then (ψ x)^2 else 0

lemma sqMSecondEvent {T C : Ω → Prop} {ψ : Ω → ℝ} {a : ℝ}
    (h : ∀ x, T x → C x ∧ a ≤ (ψ x)^2) :
    SqPrProb T * a ≤ sqMSecond C ψ := by
  apply SqPrProb_markov (fun x => if C x then (ψ x)^2 else 0)
  · intro x
    split <;> positivity
  · intro x hx
    simpa [(h x hx).1] using (h x hx).2

lemma sqMShellEvent {T C : Ω → Prop} {f ψ : Ω → ℝ} {ρ B : ℝ}
    (hr : 0 < ρ) (ht : ∀ x, T x → C x ∧ |f x + ψ x| ≤ ρ/2)
    (hb : ∀ y, ρ ≤ y → sqMSecond (fun x => C x ∧ |f x| ≤ y) ψ ≤ B*y)
    {d : ℝ} (hd : ρ ≤ d) :
    SqPrProb (fun x => T x ∧ d < |f x| ∧ |f x| ≤ 2*d) ≤ 8*B/d := by
  have hd' := hr.trans_le hd
  have hh : SqPrProb (fun x => T x ∧ d < |f x| ∧ |f x| ≤ 2*d) * (d/2)^2 ≤
      B*(2*d) := by
    refine le_trans (sqMSecondEvent ?_) (hb (2*d) (by linarith))
    rintro x ⟨hx,hl,hu⟩
    obtain ⟨hc,he⟩ := ht x hx
    refine ⟨⟨hc,hu⟩,?_⟩
    have hu' := abs_sub (f x + ψ x) (ψ x)
    rw [add_sub_cancel_right] at hu'
    rw [sq_le_sq,abs_of_pos (by positivity : 0 < d/2)]
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d/2)^2)
  convert hh using 1
  field_simp
  <;> ring

lemma sqMShellInd {T C : Ω → Prop} {f ψ : Ω → ℝ} {ρ A B : ℝ}
    (hr : 0 < ρ) (ht : ∀ x, T x → C x ∧ |f x + ψ x| ≤ ρ/2)
    (ha : SqPrProb (fun x => C x ∧ |f x| ≤ ρ) ≤ A)
    (hb : ∀ y, ρ ≤ y → sqMSecond (fun x => C x ∧ |f x| ≤ y) ψ ≤ B*y) (n : ℕ) :
    SqPrProb (fun x => T x ∧ |f x| ≤ 2^n*ρ) + 16*B/(2^n*ρ) ≤ A + 16*B/ρ := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact add_le_add_left ((SqPrProb_mono (fun x hx =>
      ⟨(ht x hx.1).1,hx.2⟩)).trans ha) _
  | succ n ih =>
    let d := 2^n*ρ
    have hd : ρ ≤ d := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    have hsplit : SqPrProb (fun x => T x ∧ |f x| ≤ 2*d) ≤
        SqPrProb (fun x => T x ∧ |f x| ≤ d) + 8*B/d := by
      refine le_trans ?_ (add_le_add_right (sqMShellEvent hr ht hb hd) _)
      refine le_trans (SqPrProb_mono ?_) (SqPrProb_or _ _)
      rintro x ⟨hx,hh⟩
      rcases le_or_gt |f x| d with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h,hh⟩
    rw [pow_succ', mul_assoc]
    have he : 8*B/d + 16*B/(2*d) = 16*B/d := by ring
    exact (add_le_add_left hsplit _).trans (by rw [add_assoc,he]; exact ih)

lemma sqMShell {T C : Ω → Prop} {f ψ : Ω → ℝ} {ρ A B : ℝ}
    (hr : 0 < ρ) (hB : 0 ≤ B) (ht : ∀ x, T x → C x ∧ |f x + ψ x| ≤ ρ/2)
    (ha : SqPrProb (fun x => C x ∧ |f x| ≤ ρ) ≤ A)
    (hb : ∀ y, ρ ≤ y → sqMSecond (fun x => C x ∧ |f x| ≤ y) ψ ≤ B*y) :
    SqPrProb T ≤ A + 16*B/ρ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((∑ x, |f x|)/ρ) (show (1:ℝ)<2 by norm_num)
  rw [div_lt_iff₀ hr] at hn
  have ht' : ∀ x, T x → T x ∧ |f x| ≤ 2^n*ρ :=
    fun x hx => ⟨hx, (single_le_sum (fun y _ => abs_nonneg (f y)) (mem_univ x)).trans hn.le⟩
  refine (SqPrProb_mono ht').trans ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (sqMShellInd hr ht ha hb n)

end




section
open Finset
open scoped Classical BigOperators

variable {Ω : Type} [Fintype Ω]

lemma sqMSlope {T C : Ω → Prop} {z ψ : Ω → ℝ} {a τ ρ B : ℝ}
    (hr : 0 < ρ) (hB : 0 ≤ B)
    (ht : ∀ x, T x → C x ∧ |a*z x + τ + ψ x| ≤ ρ/2)
    (ha : |a| * SqPrProb (fun x => C x ∧ |a*z x+τ| ≤ ρ) ≤ B*ρ)
    (hb : ∀ y, ρ ≤ y → |a| * sqMSecond (fun x => C x ∧ |a*z x+τ| ≤ y) ψ ≤ B*ρ^2*y) :
    |a| * SqPrProb T ≤ 17*B*ρ := by
  by_cases h : a = 0
  · rw [h,abs_zero,zero_mul]
    positivity
  have hp := abs_pos.mpr h
  have hh := sqMShell (A:=B*ρ/|a|) (B:=B*ρ^2/|a|) hr (by positivity) ht
    ((le_div_iff₀ hp).mpr (by rwa [mul_comm]))
    (by intro y hy; rw [div_mul_eq_mul_div, le_div_iff₀ hp,mul_comm]; exact hb y hy)
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma sqMConstantTest {T C : Ω → Prop} {ψ : Ω → ℝ} {τ ρ B : ℝ}
    (hr : 0 < ρ) (hB : 0 ≤ B)
    (ht : ∀ x, T x → C x ∧ |τ + ψ x| ≤ ρ)
    (ha : SqPrProb C ≤ B) (hb : sqMSecond C ψ ≤ B*ρ^2) :
    SqPrProb T * |τ| ≤ 2*B*ρ := by
  have hl := SqPrProb_nonneg T
  have hu := (SqPrProb_mono (fun x hx => (ht x hx).1)).trans ha
  by_cases h : |τ| ≤ 2*ρ
  · refine (mul_le_mul hu h (abs_nonneg _) hB).trans ?_
    exact le_of_eq (by ring)
  have ht' : 0 < |τ| := by linarith
  have hh : SqPrProb T * (|τ|/2)^2 ≤ B*ρ^2 := by
    refine le_trans (sqMSecondEvent ?_) hb
    intro x hx
    refine ⟨(ht x hx).1, ?_⟩
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ |τ|/2)]
    have hi := abs_sub (τ + ψ x) (ψ x)
    rw [add_sub_cancel_right] at hi
    linarith [(ht x hx).2]
  apply le_of_mul_le_mul_right _ ht'
  linarith only [hh, mul_le_mul_of_nonneg_left (le_of_not_ge h)
     (show 0 ≤ B*ρ by positivity)]

lemma sqMOffsetTest {T C : Ω → Prop} {z ψ : Ω → ℝ} {a τ ρ B : ℝ}
    (hr : 0 < ρ) (hB : 0 ≤ B) (hz : ∀ x, T x → |z x| ≤ 2)
    (ht : ∀ x, T x → C x ∧ |a*z x + τ + ψ x| ≤ ρ/2)
    (ha : SqPrProb C ≤ B) (hb : sqMSecond C ψ ≤ B*ρ^2)
    (ha' : |a| * SqPrProb (fun x => C x ∧ |a*z x+τ| ≤ ρ) ≤ B*ρ)
    (hb' : ∀ y, ρ ≤ y → |a| * sqMSecond (fun x => C x ∧ |a*z x+τ| ≤ y) ψ ≤ B*ρ^2*y) :
    SqPrProb T * |τ| ≤ 36*B*ρ := by
  have hsl := sqMSlope hr hB ht ha' hb'
  have hu := (SqPrProb_mono (fun x hx => (ht x hx).1)).trans ha
  by_cases h : |τ| ≤ 2 * |a| + 2*ρ
  · have hh := mul_le_mul_of_nonneg_left h (SqPrProb_nonneg T)
    linarith only [hh,hsl,mul_le_mul_of_nonneg_right hu hr.le]
  have hp : 0 < |τ|-2 * |a| := by linarith
  have hsec : SqPrProb T * ((|τ|-2 * |a|)/2)^2 ≤ B*ρ^2 := by
    refine le_trans (sqMSecondEvent ?_) hb
    intro x hx
    refine ⟨(ht x hx).1,?_⟩
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < (|τ|-2 * |a|)/2)]
    have hi := abs_sub (a*z x + τ + ψ x) (ψ x)
    rw [add_sub_cancel_right] at hi
    have hl := abs_sub (a*z x + τ) (a*z x)
    rw [add_sub_cancel_left, abs_mul] at hl
    linarith only [hi,hl,(ht x hx).2,le_of_not_ge h,hr,
      mul_le_mul_of_nonneg_left (hz x hx) (abs_nonneg a)]
  have hh : SqPrProb T * (|τ|-2 * |a|) ≤ 2*B*ρ := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hsec, mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ B*ρ by positivity)]
  linarith only [hh,hsl]

end



section

lemma sqMVeryLarge {R : ℕ} (h : 8*(15^1100) < R) : 1000 ≤ (R:ℝ) := by
  have hh : (15:ℕ)^3 ≤ 15^1100 := Nat.pow_le_pow_right (by decide) (by decide)
  exact_mod_cast (show 1000 ≤ R by omega)

lemma sqMGradeEstimate {R U p v d B : ℝ} (hu : 0 < U) (hv : 0 < v) (hd : 0 ≤ d)
    (_hB : 0 ≤ B) (h : 1/U ≤ p) (ht : p*d ≤ B*(R/v)) :
    v*d ≤ U*B*R := by
  have hi := (mul_le_mul_of_nonneg_right h hd).trans ht
  rw [div_mul_eq_mul_div, one_mul] at hi
  rw [div_le_iff₀ hu, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hv] at hi
  convert hi using 1 <;> ring

lemma sqMHeavyEstimate {R V p d : ℝ} (hr : 1000 ≤ R)
    (hv : 0 < V) (hd : 0 ≤ d) (hp : 1/R^902 ≤ p)
    (ht : p*d ≤ 36*(R/V)*(1/R^930)) :
    R^4*V*d ≤ 1/16 := by
  have hr' : 1 ≤ R := by linarith
  have he := sqMGradeEstimate (R:=R) (by positivity) hv hd
    (by positivity : 0 ≤ 36*(1/R^930)) hp (by rw [mul_right_comm]; exact ht)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R^4)).trans ?_
  have hi : 36*16 ≤ R^23 := by
    have := pow_le_pow_right₀ hr' (by decide : 1 ≤ 23)
    rw [pow_one] at this
    linarith
  calc
    _ = 36 / R^23 := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by simpa using hi)

lemma sqMPairEstimate {R V W p d : ℝ} (hr : 1000 ≤ R) (hv : 0 < V) (hw : 0 < W)
    (hd : 0 ≤ d) (hp : 1/R^1002 ≤ p) (hv' : V ≤ R^5*W)
    (ht : p*d ≤ 2*(R/W)*(1/R^958)) :
    (1/R^70)*V*d ≤ 1/16 := by
  have hr' : 1 ≤ R := by linarith
  have he := sqMGradeEstimate (R:=R) (by positivity) hw hd
    (by positivity : 0 ≤ 2*(1/R^958)) hp (by rw [mul_right_comm]; exact ht)
  rw [mul_assoc]
  have hi : 2*16 ≤ R^20 := by
    have := pow_le_pow_right₀ hr' (by decide : 1 ≤ 20)
    rw [pow_one] at this
    linarith
  calc
    _ ≤ (1/R^70)*((R^5*W)*d) := by gcongr
    _ = (1/R^70)*(R^5*(W*d)) := by rw [mul_assoc (R^5)]
    _ ≤ (1/R^70)*(R^5*(R^1002 * (2*(1/R^958))*R)) := by gcongr
    _ = 2/R^20 := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by simpa using hi)
end



section
open Finset
open scoped Classical BigOperators

variable {Ω : Type} [Fintype Ω]

lemma sqMReciprocal {R : ℝ} (hr : 1000 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    1/R^n < 1/8 := by
  have hh := pow_le_pow_right₀ (by linarith : 1 ≤ R) hn
  rw [pow_one] at hh
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

set_option maxRecDepth 16384 in
lemma sqMClusterPair {R V W : ℝ} {a : UnitAddCircle}
    (hr : 1000 ≤ R) (hv : 0 < V) (hw : 0 < W) (hv' : V ≤ R^5*W)
    {C T : Ω → Prop} {ψ : Ω → ℝ}
    (ht : ∀ x, T x → C x ∧ |ψ x| ≤ 1/16 ∧ ‖a + (ψ x:UnitAddCircle)‖ ≤ 1/R^958)
    (hp : 1/R^1002 ≤ SqPrProb T)
    (ha : SqPrProb C ≤ R/W)
    (hb : sqMSecond C ψ ≤ (R/W)*(1/R^958)^2) :
    1/R^70*V*‖a‖ ≤ 1/16 := by
  have hr' : 0 < R := by linarith
  obtain ⟨d,hd,he⟩ := SqTr_center a
  refine sqMPairEstimate hr hv hw (norm_nonneg _) hp hv' ?_
  rw [← he]
  exact sqMConstantTest (by positivity) (by positivity)
    (fun x hx => ⟨(ht x hx).1,sqMNoWrapPair he hd (ht x hx).2.1
      (sqMReciprocal hr (by decide)) (ht x hx).2.2⟩) ha hb

def sqMWindow (C : Ω → Prop) (z : Ω → ℝ) (s d y : ℝ) (x : Ω) : Prop :=
  C x ∧ |s*z x+d| ≤ y

set_option maxRecDepth 16384 in
lemma sqMClusterHeavy {R V s : ℝ} {a : UnitAddCircle}
    (hr : 1000 ≤ R) (hv : 0 < V)
    {C T : Ω → Prop} {ψ z : Ω → ℝ}
    (hs : |s| ≤ 1/8)
    (ht : ∀ x, T x → C x ∧ |z x| ≤ 2 ∧ |ψ x| ≤ 1/16 ∧
       ‖((s*z x:ℝ):UnitAddCircle) + a + (ψ x:UnitAddCircle)‖ ≤ (1/R^930)/2)
    (hp : 1/R^902 ≤ SqPrProb T)
    (ha : SqPrProb C ≤ R/V)
    (hb : sqMSecond C ψ ≤ (R/V)*(1/R^930)^2)
    (ha' : ∀ d, |s| * SqPrProb (sqMWindow C z s d (1/R^930)) ≤ R/V*(1/R^930))
    (hb' : ∀ d y, 1/R^930 ≤ y →
      |s| * sqMSecond (sqMWindow C z s d y) ψ ≤ R/V*(1/R^930)^2*y) :
    R^4*V*‖a‖ ≤ 1/16 := by
  have hr' : 0 < R := by linarith
  obtain ⟨d,hd,he⟩ := SqTr_center a
  refine sqMHeavyEstimate hr hv (norm_nonneg _) hp ?_
  rw [← he]
  exact sqMOffsetTest (by positivity) (by positivity) (fun x hx => (ht x hx).2.1)
    (fun x hx => ⟨(ht x hx).1, sqMNoWrapHeavy he hd hs (ht x hx).2.1 (ht x hx).2.2.1
      (by linarith [sqMReciprocal hr (n:=930) (by decide)]) (ht x hx).2.2.2⟩)
    ha hb (ha' d) (hb' d)

end




section
open Finset
open scoped Classical BigOperators

lemma sqMRealWindow {n : ℕ} (hn : 0 < n) {a d y : ℝ} (ha : 0 < |a|) (hy : 0 < y)
    (he : |a| ≤ y*n) :
    |a| * SqPrProb (fun i : Fin n => |a*sqMZ i+d| ≤ y) ≤ 3*y := by
  obtain ⟨i,j,h,_,hb⟩ := sqMWindowInterval (d:=d) (δ:=0) hn ha hy (by norm_num)
    (by simpa using hy.le) he
  rw [SqPrProb_card, Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) hb
  exact_mod_cast card_le_card (fun l hl => mem_Icc.mpr (h l (mem_filter.mp hl).2))

lemma sqMModWindow {n : ℕ} (hn : 0 < n) {a y : ℝ} (d : UnitAddCircle)
    (ha : 1/8 ≤ |a|) (hy : 0 < y) (hy' : y ≤ 1/2) (he : |a| ≤ y*n) :
    SqPrProb (fun i : Fin n => ‖((a*sqMZ i:ℝ):UnitAddCircle) + d‖ ≤ y) ≤ 84*y := by
  obtain ⟨e,heq,he'⟩ := SqTr_center d
  have ee : |e| ≤ 1/2 := by rw [he']; simpa using AddCircle.norm_le_half_period 1 (x:=d) one_ne_zero
  have ha' : 0 < |a| := by linarith
  let k := ⌊10 * |a|⌋₊
  let Q : ℤ → Fin n → Prop := fun m i => |a*sqMZ i+(e-m)| ≤ y
  have hh : ∀ i : Fin n, ‖((a*sqMZ i:ℝ):UnitAddCircle) + d‖ ≤ y →
      ∃ m ∈ sqMInt k, Q m i := by
    intro i hi
    rw [← heq,← AddCircle.coe_add,UnitAddCircle.norm_eq] at hi
    let m := round (a*sqMZ i+e)
    refine ⟨m,sqMIntSpec.mpr ?_,?_⟩
    · have h1 := (sqMZBound i)
      have h2 := abs_sub (a*sqMZ i+e) (a*sqMZ i+e-m)
      rw [sub_sub_cancel] at h2
      have h3 := abs_add_le (a*sqMZ i) e
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ sqMZ i)] at h3
      have h4 : |(m:ℝ)| ≤ 10 * |a| := by
        change |a*sqMZ i+e-(m:ℝ)| ≤ y at hi
        linarith [mul_le_mul_of_nonneg_left h1.2 ha'.le]
      have h5 : (m.natAbs:ℝ) ≤ 10 * |a| := by simpa using h4
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.le_floor h5
    · unfold Q m
      rwa [←add_sub_assoc]
  refine (SqPrProb_union (sqMInt k) Q hh).trans ?_
  apply le_of_mul_le_mul_left _ ha'
  rw [mul_sum]
  have hcard : ((sqMInt k).card:ℝ) ≤ 28 * |a| := by
    rw [sqMIntCard]
    push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 10 * |a|)
    unfold k
    linarith
  calc
    _ ≤ ∑ _m ∈ sqMInt k, 3*y :=
      sum_le_sum fun m _ => sqMRealWindow hn ha' hy he
    _ = ((sqMInt k).card:ℝ) * (3*y) := by simp
    _ ≤ 28 * |a| * (3*y) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

lemma sqMExpectPair {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (F : Ω × Λ → ℝ) :
    (𝔼 x, F x) = 𝔼 w, 𝔼 i, F (w,i) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type, ←sum_div,div_div]
  rw [mul_comm (Fintype.card Ω : ℝ)]

lemma sqMModWithShift {n : ℕ} (hn : 0 < n) {a y : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (d : Ω → UnitAddCircle) (ha : 1/8 ≤ |a|) (hy : 0 < y) (hy' : y ≤ 1/2) (he : |a| ≤ y*n) :
    SqPrProb (fun p : Ω × Fin n => ‖((a*sqMZ p.2:ℝ):UnitAddCircle) + d p.1‖ ≤ y) ≤ 84*y := by
  unfold SqPrProb
  rw [sqMExpectPair]
  conv_rhs => rw [← Fintype.expect_const (ι:=Ω) (84*y)]
  exact expect_le_expect fun w _ => sqMModWindow hn (d w) ha hy hy' he
end




section
open Finset
open scoped Classical BigOperators

variable {n : ℕ} {Ω : Type} [Fintype Ω]

def sqMIntervalMean (F : Ω × Fin n → ℝ) (δ B : ℝ) : Prop :=
  ∀ i j : Fin n, δ*n ≤ ((Icc i j).card:ℝ) →
      (𝔼 k ∈ Icc i j, 𝔼 w, F (w,k)) ≤ B

lemma sqMExpectSwap (F : Ω × Fin n → ℝ) :
    (𝔼 x, F x) = 𝔼 i, 𝔼 w, F (w,i) := by
  rw [sqMExpectPair,expect_comm]

lemma sqMMeanAll (hn : 0 < n) {F : Ω × Fin n → ℝ} {δ B : ℝ} (hd : δ ≤ 1)
    (hmean : sqMIntervalMean F δ B) : (𝔼 x, F x) ≤ B := by
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have he : Icc i j = univ := by
    ext x
    simp only [mem_Icc,mem_univ,iff_true]
    change 0 ≤ x.val ∧ x.val ≤ n-1
    omega
  rw [sqMExpectSwap,← he]
  exact hmean _ _ (by rw [he,card_univ,Fintype.card_fin]; simpa using
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n))

lemma sqMMeanWindow (hn : 0 < n) {a d y δ B : ℝ}
    (hy : 0 < y) (hd : δ ≤ 1) (hd' : |a| * δ ≤ y) (he : |a| ≤ y*n)
    {F : Ω × Fin n → ℝ} (hF : ∀ x, 0 ≤ F x) (hB : 0 ≤ B)
    (hmean : sqMIntervalMean F δ B) :
    |a| * (𝔼 x : Ω × Fin n, if |a*sqMZ x.2+d| ≤ y then F x else 0) ≤ 3*B*y := by
  by_cases ha : a=0
  · rw [ha,abs_zero,zero_mul]; positivity
  obtain ⟨i,j,h,hl,hcard⟩ := sqMWindowInterval (d:=d) hn (abs_pos.mpr ha) hy hd hd' he
  let J := Icc i j
  let Y : Fin n → ℝ := fun k => 𝔼 w, F (w,k)
  have hy' : ∑ k ∈ J, Y k ≤ B * J.card := by
    rcases J.eq_empty_or_nonempty with ht|ht
    · simp [ht]
    have hm := hmean i j hl
    rw [expect_eq_sum_div_card] at hm
    exact (div_le_iff₀ (by exact_mod_cast ht.card_pos : 0 < (J.card:ℝ))).mp hm
  have hw : (𝔼 x : Ω × Fin n, if |a*sqMZ x.2+d| ≤ y then F x else 0) ≤
      (∑ k ∈ J, Y k) / n := by
    rw [sqMExpectSwap, Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sum_filter_of_ne (p:=fun k => |a*sqMZ k+d| ≤ y) (by
      intro k _ hne
      by_contra ht
      simp [ht] at hne)]
    apply le_trans (b:=∑ k ∈ univ.filter (fun k : Fin n => |a*sqMZ k+d| ≤ y), Y k)
    · apply le_of_eq
      exact sum_congr rfl fun k hk => by simp [(mem_filter.mp hk).2,Y]
    · refine sum_le_sum_of_subset_of_nonneg (fun k hk =>
        mem_Icc.mpr (h k (mem_filter.mp hk).2)) (fun k _ _ => ?_)
      exact expect_nonneg fun w _ => hF _
  refine (mul_le_mul_of_nonneg_left (hw.trans
    (div_le_div_of_nonneg_right hy' (by positivity))) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hcard hB
  unfold J
  linarith only [hh]

end




section
open Finset
open scoped Classical BigOperators

variable {n : ℕ} {Ω : Type} [Fintype Ω]

noncomputable def sqMOn (C : Ω → Prop) (f : Ω → ℝ) (x : Ω) : ℝ := if C x then f x else 0

def sqMLocal (C : Ω × Fin n → Prop) (ψ : Ω × Fin n → ℝ) (δ ρ B : ℝ) : Prop :=
  sqMIntervalMean (sqMOn C (fun _ => 1)) δ (B/3) ∧
  sqMIntervalMean (sqMOn C (fun x => (ψ x)^2)) δ ((B/3)*ρ^2)

def sqMConditional (C : Ω × Fin n → Prop) (ψ : Ω × Fin n → ℝ) (a ρ B : ℝ) : Prop :=
  SqPrProb C ≤ B ∧ sqMSecond C ψ ≤ B*ρ^2 ∧
  (∀ d, |a| * SqPrProb (sqMWindow C (fun x => sqMZ x.2) a d ρ) ≤ B*ρ) ∧
  (∀ d y, ρ ≤ y → |a| * sqMSecond (sqMWindow C (fun x => sqMZ x.2) a d y) ψ ≤ B*ρ^2*y)

lemma sqMLocalCondition {δ ρ a B : ℝ} {C : Ω × Fin n → Prop} {ψ : Ω × Fin n → ℝ}
    (hn : 0 < n) (hr : 0 < ρ) (hd : δ ≤ 1) (ha : |a| * δ ≤ ρ)
    (he : |a| ≤ ρ*n) (hB : 0 ≤ B) (h : sqMLocal C ψ δ ρ B) :
    sqMConditional C ψ a ρ B := by
  have hb : B/3 ≤ B := by linarith
  refine ⟨(sqMMeanAll hn hd h.1).trans hb,
    (sqMMeanAll hn hd h.2).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)),?_,?_⟩
  · intro d
    have hh := sqMMeanWindow (d:=d) hn hr hd ha he (F:=sqMOn C (fun _ => 1))
      (fun x => by unfold sqMOn; split <;> norm_num) (by positivity) h.1
    rw [show 3*(B/3) = B by ring] at hh
    refine le_trans (le_of_eq ?_) hh
    apply congrArg (|a| * ·)
    unfold SqPrProb
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : C x <;> simp [hx,sqMWindow,sqMOn]
  · intro d y hy
    have he' := he.trans (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _))
    have hh := sqMMeanWindow (d:=d) hn (hr.trans_le hy) hd (ha.trans hy) he'
      (F:=sqMOn C (fun x => (ψ x)^2))
      (fun x => by unfold sqMOn; split <;> positivity) (by positivity) h.2
    rw [show 3*(B/3*ρ^2) = B*ρ^2 by ring] at hh
    refine le_trans (le_of_eq ?_) hh
    apply congrArg (|a| * ·)
    unfold sqMSecond
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : C x <;> simp [hx,sqMWindow,sqMOn]

set_option maxRecDepth 16384 in
lemma sqMLocalHeavy {R V a δ : ℝ} {C T : Ω × Fin n → Prop} {ψ : Ω × Fin n → ℝ}
    {d : UnitAddCircle} (hr : 1000 ≤ R) (hv : 0 < V) (hn : 0 < n)
    (hd : δ ≤ 1/R^930) (he : |a| ≤ (1/R^930)*n) (ha : |a| ≤ 1/8)
    (ht : ∀ x, T x → C x ∧ |ψ x| ≤ 1/16 ∧
       ‖((a*sqMZ x.2:ℝ):UnitAddCircle) + d + (ψ x:UnitAddCircle)‖ ≤ (1/R^930)/2)
    (hp : 1/R^902 ≤ SqPrProb T)
    (h : sqMLocal C ψ δ (1/R^930) (R/V)) :
    R^4*V*‖d‖ ≤ 1/16 := by
  have hr' : 0 < R := by linarith
  have hd' : δ ≤ 1 := hd.trans (by linarith [sqMReciprocal hr (n:=930) (by decide)])
  have h1 : |a| * δ ≤ 1/R^930 :=
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  obtain ⟨h0,h1',h2,h3⟩ := sqMLocalCondition hn (by positivity) hd' h1 he (by positivity) h
  refine sqMClusterHeavy hr hv ha ?_ hp h0 h1' h2 h3
  intro x hx
  have hb := sqMZBound x.2
  exact ⟨(ht x hx).1,abs_le.mpr ⟨by linarith,hb.2⟩,(ht x hx).2⟩
end




section
open Finset
open scoped Classical BigOperators

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

def sqMTestPass (C : Ω × Fin n → Prop) (ψ : Ω → ℝ)
    (a : ℝ) (d : UnitAddCircle) (ε : ℝ) (x : Ω × Fin n) : Prop :=
  C x ∧ ‖((a*sqMZ x.2:ℝ):UnitAddCircle) + d + (ψ x.1:UnitAddCircle)‖ ≤ ε

set_option maxRecDepth 16384 in
lemma sqMDiscardSlope {R a : ℝ} {C : Ω × Fin n → Prop} {ψ : Ω → ℝ}
    {d : UnitAddCircle} (hr : 1000 ≤ R) (hn : 0 < n)
    (he : |a| ≤ ((1/R^930)/2)*n)
    (hp : 1/R^902 ≤ SqPrProb (sqMTestPass C ψ a d ((1/R^930)/2))) :
    |a| ≤ 1/8 := by
  by_contra! h
  have hr' : 1 ≤ R := by linarith
  have h1 := sqMModWithShift hn (fun w => d+(ψ w:UnitAddCircle)) h.le
    (by positivity) (by linarith [sqMReciprocal hr (n:=930) (by decide)]) he
  have h2 : 1/R^902 ≤ 84*((1/R^930)/2) := by
    refine hp.trans ((SqPrProb_mono ?_).trans h1)
    intro x hx
    simpa only [add_assoc] using hx.2
  have h3 : 42 < R^28 := by
    have := pow_le_pow_right₀ hr' (by decide : 1 ≤ 28)
    rw [pow_one] at this
    linarith
  have h4 : 84*((1/R^930)/2) < 1/R^902 := by
    field_simp
    linarith
  exact h4.not_ge h2

set_option maxRecDepth 16384 in
lemma sqMHeavyJoint {R V a : ℝ} {C : Ω × Fin n → Prop} {ψ : Ω → ℝ}
    {d : UnitAddCircle} (hr : 1000 ≤ R) (hv : 0 < V) (hn : 0 < n)
    (he : |a| ≤ ((1/R^930)/2)*n)
    (hψ : ∀ w, |ψ w| ≤ 1/16)
    (hp : 1/R^902 ≤ SqPrProb (sqMTestPass C ψ a d ((1/R^930)/2)))
    (h : sqMLocal C (fun x => ψ x.1) (1/R^2000) (1/R^930) (R/V)) :
    R^4*V*‖d‖ ≤ 1/16 := by
  have hr' : 1 ≤ R := by linarith
  have ha := sqMDiscardSlope hr hn he hp
  refine sqMLocalHeavy hr hv hn ?_ ?_ ha ?_ hp h
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr' (by decide))
  · exact he.trans (mul_le_mul_of_nonneg_right (by
      linarith [show 0 < 1/R^930 by positivity]) (Nat.cast_nonneg _))
  · intro x hx
    exact ⟨hx.1,hψ _,hx.2⟩

end




section
open Finset
open scoped Classical BigOperators

variable {X Ω : Type} [AddCommGroup X] {P : SqTrLaw}

def sqMDisplay (P : SqTrLaw) (g : P.ι → UnitAddCircle)
    (b : P.ι → X →+ UnitAddCircle) (f : P.ι → Ω → UnitAddCircle)
    (φ : P.ι → Ω → ℝ) (row : Ω → X) (l : Ω → ℕ) (i : ℕ) : Prop :=
  ∀ r ∈ P.good, ∀ w, i ≤ l w → f r w = b r (row w) + g r + (φ r w:UnitAddCircle)

lemma sqMDisplayDiff {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {b : P.ι → X →+ UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X} {l : Ω → ℕ}
    {L : X →+ ℤ} {i : ℕ} {u : ℝ} {r t : P.ι} {k : ℤ}
    (h : sqMDisplay P g b f φ row l i) (hr : r ∈ P.good) (ht : t ∈ P.good)
    (he : b r-b t = k • sqMLabel L u) (w : Ω) (hl : i ≤ l w) :
    f r w - f t w = (((k:ℝ)*(L (row w):ℝ)*u:ℝ):UnitAddCircle) +
      (g r-g t) + ((φ r w-φ t w:ℝ):UnitAddCircle) := by
  have hh := DFunLike.congr_fun he (row w)
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, sqMLabelApply,
    ←AddCircle.coe_zsmul,zsmul_eq_mul] at hh
  rw [h r hr w hl,h t ht w hl, mul_assoc,←hh,AddCircle.coe_sub]
  abel

lemma sqMRemoveShift {d z : UnitAddCircle} {a b ε δ : ℝ}
    (hz : z = (a:UnitAddCircle)+d) (h : ‖z‖ ≤ ε) (hab : |a-b| ≤ δ) :
    ‖(b:UnitAddCircle)+d‖ ≤ ε + δ := by
  have he : (b:UnitAddCircle)+d = z - ((a-b:ℝ):UnitAddCircle) := by
    rw [hz, AddCircle.coe_sub]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h ((SqTr_mod_le _).trans hab))

lemma sqMScalarError {k : ℤ} {W : ℕ} {x y δ : ℝ}
    (hk : |k| ≤ 2*(W:ℤ)) (hh : 2*(W:ℝ) * |x-y| ≤ δ) :
    |(k:ℝ)*x - k*y| ≤ δ := by
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)).trans hh

lemma sqMLaterTest {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {b : P.ι → X →+ UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X} {l : Ω → ℕ}
    {L : X →+ ℤ} {i W : ℕ} {u δ : ℝ} {r t : P.ι}
    (h : sqMDisplay P g b f φ row l i) (hr : r ∈ P.good) (ht : t ∈ P.good)
    (hne : sqMNear (sqMLabel L u) W (b r) (b t))
    (hsmall : ∀ w, i < l w → 2*(W:ℝ) * |(L (row w):ℝ)*u| ≤ δ)
    {w : Ω} (hl : i < l w) (hf : ‖f r w - f t w‖ ≤ 2*δ) :
    ‖g r - g t + ((φ r w-φ t w:ℝ):UnitAddCircle)‖ ≤ 3*δ := by
  obtain ⟨k,hk,he⟩ := hne
  have hh := sqMDisplayDiff h hr ht he w hl.le
  rw [mul_assoc, add_assoc] at hh
  have hb : |(k:ℝ)*((L (row w):ℝ)*u)-0| ≤ δ := by
    rw [sub_zero,abs_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)).trans (hsmall w hl)
  have := sqMRemoveShift hh hf hb
  simpa only [AddCircle.coe_zero,zero_add,show 2*δ+δ=3*δ by ring] using this
end



section
open Finset
open scoped Classical BigOperators

variable {X G Ω I D : Type} [AddCommGroup X] [AddCommGroup G] [DecidableEq G]
    [Fintype I] [Fintype D] [Fintype Ω] {P : SqTrLaw}

def sqMLayerMoment (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle) (φ : P.ι → Ω → ℝ)
    (b : P.ι → G) (l : Ω → ℕ) (s : G) (i j R W : ℕ) (δ : ℝ) : Prop :=
  ∀ k ≤ 1100, ∀ h : Fin k → P.ι, (∀ t, h t ∈ P.good) → ∀ r ∈ P.good, ∀ t ∈ P.good,
    sqMSecond (sqMLayerEvent l i j (f ∘ h) (2*δ)) (φ r-φ t) ≤
      sqMPopulation R (sqMVol (b ∘ h) s (R^380) W) * (1/(R:ℝ)^958)^2

lemma sqMIntervalGrade {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {b : P.ι → X →+ UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X} {l : Ω → ℕ}
    {L : X →+ ℤ} {i j W R K n u : ℕ} {e δ B : ℝ}
    {v : Ω → D → ℤ} {x : I → Ω} {T : Finset I}
    {b' : P.ι → G} {s' : G} {W' : ℕ} {V V' : ℝ}
    (hr : 1000 ≤ (R:ℝ)) (hδ : 3*δ ≤ 1/(R:ℝ)^958)
    (ho : sqMObserved v l x T K R n u B δ)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T (B/2) (f t))
    (h : sqMDisplay P g b f φ row l i)
    (hsmall : ∀ w, i < l w → 2*(W:ℝ) * |(L (row w):ℝ)*e| ≤ δ)
    (hφ : ∀ r ∈ P.good, ∀ t ∈ P.good, ∀ w, |φ r w - φ t w| ≤ 1/16)
    (hij : i < j) (hj : j ≤ K)
    (he : sqMCumul T (l ∘ x) i+u ≤ sqMCumul T (l ∘ x) j)
    (hp : sqMLayerBound P f b' l s' (i+1) j R W' δ 1)
    (hm : sqMLayerMoment P f φ b' l s' (i+1) j R W' δ)
    (hv : 1 ≤ V) (hs : sqMStop P b' s' W' R V')
    (hh : V ≤ (R:ℝ)^5*V') :
    sqMGradeRadius P g b (sqMLabel L e) W (1/(R:ℝ)^70*V) := by
  intro r hr' t ht hnear
  have hcnt : u ≤ (sqMIndex T (l ∘ x) (i+1) j).card :=
    by have h1 := sqMIndexSplit (T:=T) (l:=l ∘ x) hij.le; omega
  have hv' : 0 < V' := lt_of_lt_of_le zero_lt_one hs.1
  have hpop := sqMPopulationSmall hr hv' hs.2.1
  obtain ⟨k,hk,z,hz,hz'⟩ := sqMStopTuple hs
  have h1 := hp k hk.le z hz
  have h2 := hm k hk.le z hz r hr' t ht
  rw [one_mul,←hz'] at h1
  rw [←hz'] at h2
  have h3 := hpop.trans (show ((R:ℝ)/V')/3 ≤ (R:ℝ)/V' by
    exact div_le_self (by positivity) (by norm_num))
  have hprob := sqMObservedJoint ho (Nat.le_trans hij hj) hj hcnt hf hk.le hz hr' ht
  refine sqMClusterPair hr (lt_of_lt_of_le zero_lt_one hv) hv' hh ?_ hprob
    (h1.trans h3) (h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)))
  intro w hw
  exact ⟨hw.1,hφ r hr' t ht w,
    (sqMLaterTest h hr' ht hnear hsmall hw.1.1.1 hw.2).trans hδ⟩
end



section
open Finset
open scoped Classical BigOperators

variable {X Ω A : Type} [AddCommGroup X] {P : SqTrLaw}

structure sqMFiber (P : SqTrLaw) (l : Ω → ℕ) (i R N : ℕ) (q : A × Fin N → Ω)
    (φ : P.ι → Ω → ℝ) (ψ : P.ι → A → ℝ) (row : Ω → X) (L : X →+ ℤ)
    (e a δ : ℝ) (W : ℕ) [Fintype Ω] [Fintype A] : Prop where
  positive : 0 < N
  level : ∀ x, l (q x) = i
  prob : ∀ p : Ω → Prop, (R:ℝ)^100 * SqPrProb (fun w => l w = i ∧ p w) ≤
    SqPrProb (fun x => p (q x))
  independent : ∀ t ∈ P.good, ∀ x, φ t (q x) = ψ t x.1
  scalar : ∀ x, 2*(W:ℝ) * |(L (row (q x)):ℝ)*e-a*sqMZ x.2| ≤ δ
  width : 2*(W:ℝ) * |a| ≤ ((1/(R:ℝ)^930)/2)*N

variable [Fintype Ω] [Fintype A] {g : P.ι → UnitAddCircle}
    {f : P.ι → Ω → UnitAddCircle} {b : P.ι → X →+ UnitAddCircle}
    {φ : P.ι → Ω → ℝ} {ψ : P.ι → A → ℝ}
    {row : Ω → X} {l : Ω → ℕ} {L : X →+ ℤ} {i W N R : ℕ}
    {e a δ : ℝ} {r t : P.ι} {q : A × Fin N → Ω}

lemma sqMFiberTest (hfib : sqMFiber P l i R N q φ ψ row L e a δ W)
    (h : sqMDisplay P g b f φ row l i) (hr : r ∈ P.good) (ht : t ∈ P.good)
    {k : ℤ} (hk : |k| ≤ 2*(W:ℤ)) (he : b r-b t = k • sqMLabel L e)
    {x : A × Fin N} (hf : ‖f r (q x) - f t (q x)‖ ≤ 2*δ) :
    ‖(((k:ℝ)*a*sqMZ x.2:ℝ):UnitAddCircle) + (g r-g t) +
        ((ψ r x.1-ψ t x.1:ℝ):UnitAddCircle)‖ ≤ 3*δ := by
  have hh := sqMDisplayDiff h hr ht he (q x) (hfib.level x).ge
  rw [mul_assoc, add_assoc, hfib.independent r hr, hfib.independent t ht] at hh
  have hb := sqMScalarError hk (hfib.scalar x)
  rw [mul_assoc,add_assoc]
  exact (sqMRemoveShift hh hf hb).trans (by linarith)

lemma sqMScaledLow {z y R : ℝ} (hr : 0 < R) (h1 : 1/R^1002 ≤ z)
    (h2 : R^100*z ≤ y) : 1/R^902 ≤ y := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R^100)).trans h2)
  exact le_of_eq (by field_simp)

lemma sqMFiberPass (hfib : sqMFiber P l i R N q φ ψ row L e a δ W)
    (h : sqMDisplay P g b f φ row l i) (hr : r ∈ P.good) (ht : t ∈ P.good)
    (hR : 0 < (R:ℝ)) (hδ : 3*δ ≤ (1/(R:ℝ)^930)/2)
    {k : ℤ} (hk : |k| ≤ 2*(W:ℤ)) (he : b r-b t = k • sqMLabel L e)
    {m : ℕ} {z : Fin m → P.ι}
    (hp : 1/(R:ℝ)^1002 ≤ SqPrProb (sqMJointEvent P f z l i i r t (2*δ))) :
    1/(R:ℝ)^902 ≤ SqPrProb (sqMTestPass
      ((sqMLayerEvent l i i (f ∘ z) (2*δ)) ∘ q) (ψ r-ψ t) (k*a)
      (g r-g t) ((1/(R:ℝ)^930)/2)) := by
  have hl := hfib.prob (sqMJointEvent P f z l i i r t (2*δ))
  refine (sqMScaledLow hR (hp.trans (SqPrProb_mono ?_)) hl).trans (SqPrProb_mono ?_)
  · intro w hw
    exact ⟨le_antisymm hw.1.1.2 hw.1.1.1,hw⟩
  · intro x hx
    exact ⟨hx.1,(sqMFiberTest hfib h hr ht hk he hx.2).trans hδ⟩
end



section
open Finset
open scoped Classical BigOperators

variable {X A Ω I D : Type} [AddCommGroup X] [Fintype A] [Nonempty A]
    [Fintype I] [Fintype D] [Fintype Ω] {P : SqTrLaw}

def sqMLocalMoment (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle) (ψ : P.ι → A → ℝ)
    (b : P.ι → X →+ UnitAddCircle) (l : Ω → ℕ) (s : X →+ UnitAddCircle)
    (i R W : ℕ) {N : ℕ} (q : A × Fin N → Ω) (δ : ℝ) : Prop :=
  ∀ k ≤ 1100, ∀ h : Fin k → P.ι, (∀ t, h t ∈ P.good) → ∀ r ∈ P.good, ∀ t ∈ P.good,
    let C := (sqMLayerEvent l i i (f ∘ h) (2*δ)) ∘ q
    let V := sqMVol (b ∘ h) s (R^380) W
    sqMIntervalMean (sqMOn C (fun _ => 1)) (1/(R:ℝ)^2000) (sqMPopulation R V) ∧
    sqMIntervalMean (sqMOn C (fun w => (ψ r w.1 - ψ t w.1)^2)) (1/(R:ℝ)^2000)
      (sqMPopulation R V * (1/(R:ℝ)^930)^2)

lemma sqMIntervalMono {N : ℕ} {F : A × Fin N → ℝ} {a b d : ℝ}
    (h : sqMIntervalMean F d a) (h' : a ≤ b) : sqMIntervalMean F d b :=
  fun i j hδ => (h i j hδ).trans h'

lemma sqMSingleGrade {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {b : P.ι → X →+ UnitAddCircle} {φ : P.ι → Ω → ℝ} {row : Ω → X} {l : Ω → ℕ}
    {L : X →+ ℤ} {i W R K n u N : ℕ} {e a δ B : ℝ}
    {v : Ω → D → ℤ} {x : I → Ω} {T : Finset I}
    {q : A × Fin N → Ω} {ψ : P.ι → A → ℝ} {V : ℝ}
    (hr : 1000 ≤ (R:ℝ)) (hδ : 3*δ ≤ (1/(R:ℝ)^930)/2)
    (ho : sqMObserved v l x T K R n u B δ)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T (B/2) (f t))
    (h : sqMDisplay P g b f φ row l i)
    (hφ : ∀ r ∈ P.good, ∀ t ∈ P.good, ∀ w, |φ r w - φ t w| ≤ 1/16)
    (hi : i ≤ K) (he : sqMHeavy (sqMCumul T (l ∘ x)) u i)
    (hfib : sqMFiber P l i R N q φ ψ row L e a δ W)
    (hm : sqMLocalMoment P f ψ b l (sqMLabel L e) i R W q δ)
    (hs : sqMStop P b (sqMLabel L e) W R V) :
    sqMGradeRadius P g b (sqMLabel L e) W ((R:ℝ)^4*V) := by
  intro r hr' t ht hnear
  have hcnt : u ≤ (sqMIndex T (l ∘ x) i i).card := by
    have hh := sqMIndexSingle T (l ∘ x) i
    unfold sqMHeavy at he
    omega
  have hv := lt_of_lt_of_le zero_lt_one hs.1
  have hpop := sqMPopulationSmall hr hv hs.2.1
  obtain ⟨k,hk,z,hz,hz'⟩ := sqMStopTuple hs
  obtain ⟨m,habs,hme⟩ := hnear
  have hl := hm k hk.le z hz r hr' t ht
  dsimp only at hl
  rw [←hz'] at hl
  have hp := sqMObservedJoint ho hi hi hcnt hf hk.le hz hr' ht
  have hpf := sqMFiberPass hfib h hr' ht (by linarith) hδ habs hme hp
  refine sqMHeavyJoint hr hv hfib.positive ?_ ?_ hpf ⟨sqMIntervalMono hl.1 hpop,
    sqMIntervalMono hl.2 (mul_le_mul_of_nonneg_right hpop (sq_nonneg _))⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast habs) (abs_nonneg _)).trans hfib.width
  · intro w
    have h1 := hφ r hr' t ht (q (w,⟨0,hfib.positive⟩))
    rw [hfib.independent r hr',hfib.independent t ht] at h1
    exact h1
end




section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {A Ω I D : Type} [Fintype A] [Nonempty A] [Fintype Ω] [Fintype I] [Fintype D]
    {P : SqTrLaw}

theorem sqMReduce {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    (b : ∀ i, P.ι → X i →+ UnitAddCircle) (L : ∀ i, X i →+ ℤ)
    (row : ∀ i, Ω → X i) (W N : ℕ → ℕ) (e a : ℕ → ℝ)
    (q : ∀ i, A × Fin (N i) → Ω) (φ : P.ι → Ω → ℝ) (ψ : P.ι → A → ℝ)
    {l : Ω → ℕ} {R K n u : ℕ} {δ B : ℝ} {v : Ω → D → ℤ} {x : I → Ω} {T : Finset I}
    (hr : 8*(15^1100) < R) (hu : 0 < u) (htot : 1000*u ≤ T.card) (hl : ∀ w, l w ≤ K)
    (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g (R^998))
    (hL : ∀ i ≤ K, Function.Surjective (L i))
    (he : ∀ i ≤ K, 0 < e i) (hw : ∀ i ≤ K, (W i:ℝ)*e i < 1)
    (hrough : ∀ i ≤ K, SqTwRough (sqMMaxDet R * R) (Nat.card (L i).ker))
    (hδ : 3*δ ≤ 1/(R:ℝ)^958) (hδ' : 3*δ ≤ (1/(R:ℝ)^930)/2)
    (ho : sqMObserved v l x T K R n u B δ)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T (B/2) (f t))
    (hφ : ∀ r ∈ P.good, ∀ t ∈ P.good, ∀ w, |φ r w - φ t w| ≤ 1/16)
    (hdisp : ∀ i ≤ K, sqMDisplay P g (b i) f φ (row i) l i)
    (hsmall : ∀ i ≤ K, ∀ w, i < l w →
      2*(W i:ℝ) * |(L i (row i w):ℝ)*e i| ≤ δ)
    (hfib : ∀ i ≤ K, sqMFiber P l i R (N i) (q i) φ ψ (row i) (L i) (e i) (a i) δ (W i))
    (hbound : ∀ i j : ℕ, i ≤ j → j ≤ K →
      sqMLayerBound P f (b j) l (sqMLabel (L j) (e j)) i j R (W j) δ 1)
    (hmoment : ∀ i j : ℕ, i ≤ j → j ≤ K →
      sqMLayerMoment P f φ (b j) l (sqMLabel (L j) (e j)) i j R (W j) δ)
    (hbig : ∀ i ≤ K, sqMLayerBound P f (b i) l (sqMLabel (L i) (e i)) i i R (W i) δ
       ((R:ℝ)^100))
    (hlocal : ∀ i ≤ K, sqMLocalMoment P f ψ (b i) l (sqMLabel (L i) (e i)) i R (W i)
       (q i) δ) :
    ∃ i ≤ K, 200*u ≤ sqMCumul T (l ∘ x) i ∧ sqMCumul T (l ∘ x) i ≤ 801*u ∧
       sqMResult P (b i) (L i) R (W i) (e i) := by
  have hr' := sqMVeryLarge hr
  have hr0 : 0 < (R:ℝ) := by linarith
  have hfull : 1000*u ≤ sqMCumul T (l ∘ x) K := by
    rwa [sqMCumulEnd (T:=T) (l:=l ∘ x) (fun i _ => hl (x i))]
  have hh := fun t ht => sqMPhaseBudget (hf t ht) ho.nonneg
  refine sqMSelection b L W e hr hu (sqMCumulMono T (l ∘ x)) hfull hg h hL he hw hrough
    ?_ ?_ ?_ ?_
  · intro i hi hcnt
    rw [← sqMIndexPrefix] at hcnt
    exact sqMLayerMax (a:=1002) hr' ho (Nat.zero_le K) hi hcnt hh
      (sqMScalarInj (hL _ hi) (he _ hi) (hw _ hi)) le_rfl (by norm_num)
      (by rw [one_mul]) (hbound 0 i (Nat.zero_le _) hi)
  · intro i hi heavy
    have hc : u ≤ (sqMIndex T (l ∘ x) i i).card := by
      have hh' := sqMIndexSingle T (l ∘ x) i
      unfold sqMHeavy at heavy
      omega
    exact sqMLayerMax (a:=902) hr' ho hi hi hc hh
      (sqMScalarInj (hL _ hi) (he _ hi) (hw _ hi)) (by decide)
      (by positivity) (le_of_eq (by field_simp)) (hbig i hi)
  · intro i hi hh' V hs
    exact sqMSingleGrade hr' hδ' ho hf (hdisp i hi) hφ hi hh' (hfib i hi) (hlocal i hi) hs
  · intro i j hij hj _ hgap _ V V' hs hs' hh'
    have hi := hij.le.trans hj
    exact sqMIntervalGrade hr' hδ ho hf (hdisp i hi) (hsmall i hi) hφ hij hj hgap
      (hbound _ _ hij hj) (hmoment _ _ hij hj) hs.1 hs' hh'
end




section
open Finset
open scoped Classical BigOperators

variable {Ω A : Type} [Fintype Ω] [Fintype A] {K i j : ℕ} {l : Ω → ℕ}
    {N : ℕ → ℕ} {q : ∀ i, A × Fin (N i) → Ω}

def sqMDisintegrate (K : ℕ) {N : ℕ → ℕ} (q : ∀ i, A × Fin (N i) → Ω) : Prop :=
  ∀ F : Ω → ℝ, (𝔼 w, F w) = 𝔼 i ∈ range (K+1), 𝔼 y, F (q i y)

def sqMRestrict (l : Ω → ℕ) (i j : ℕ) (C : Ω → Prop) (w : Ω) : Prop :=
  (i ≤ l w ∧ l w ≤ j) ∧ C w

lemma sqMDisintegrateOn (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) (C : Ω → Prop) (F : Ω → ℝ) (i j : ℕ) :
    (𝔼 w, sqMOn (sqMRestrict l i j C) F w) =
    𝔼 z ∈ range (K+1), if i ≤ z ∧ z ≤ j then 𝔼 y, sqMOn C F (q z y) else 0 := by
  rw [hd]
  apply expect_congr rfl
  intro z hz
  have hh := hl z (Nat.le_of_lt_succ (mem_range.mp hz))
  by_cases h : i ≤ z ∧ z ≤ j
  · rw [if_pos h]
    exact expect_congr rfl fun y _ => by simp only [sqMOn,sqMRestrict,hh,h,true_and]
  · rw [if_neg h]
    exact expect_eq_zero fun y _ => by simp only [sqMOn,sqMRestrict,hh,h,false_and,if_false]

lemma sqMDisintegrateUpper (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) (C : Ω → Prop) (F : Ω → ℝ)
    (hj : j ≤ K) {U : ℝ} (hu : 0 ≤ U)
    (h : ∀ z, i ≤ z → z ≤ j → (𝔼 y, sqMOn C F (q z y)) ≤ U) :
    (𝔼 w, sqMOn (sqMRestrict l i j C) F w) ≤ U := by
  have hn : (range (K+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  rw [sqMDisintegrateOn hd hl C F]
  conv_rhs => rw [← expect_const hn U]
  apply expect_le_expect
  intro z hz
  split
  · next hh => exact h z hh.1 hh.2
  · exact hu

lemma sqMDisintegrateOne (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) (C : Ω → Prop) (F : Ω → ℝ)
    (hi : i ≤ K) :
    ((K:ℝ)+1) * (𝔼 w, sqMOn (sqMRestrict l i i C) F w) =
      𝔼 y, sqMOn C F (q i y) := by
  rw [sqMDisintegrateOn hd hl C F,expect_eq_sum_div_card,card_range,Nat.cast_add,
    Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)) (by
    intro z _ hne; exact if_neg (by omega))]
  simp

set_option maxRecDepth 4096 in
lemma sqMDisintegrateExact (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i)
    {R : ℕ} (hK : K+1=R^100) (hi : i ≤ K) (C : Ω → Prop) :
    (R:ℝ)^100 * SqPrProb (fun w => l w = i ∧ C w) =
    SqPrProb (fun y => C (q i y)) := by
  have he := sqMDisintegrateOne hd hl C (fun _ => 1) hi
  rw [show (K:ℝ)+1 = (R:ℝ)^100 by exact_mod_cast hK] at he
  have hp : sqMRestrict l i i C = (fun w => l w = i ∧ C w) := by
    funext w
    simp only [sqMRestrict, le_antisymm_iff]
    tauto
  rw [hp] at he
  exact he
end



section
open Finset
open scoped Classical BigOperators

abbrev sqMBackground (A : Type) (K : ℕ) (N : ℕ → ℕ) :=
  A × ((i : Fin (K+1)) → Fin (N i.val))

abbrev sqMSample (A : Type) (K : ℕ) (N : ℕ → ℕ) :=
  sqMBackground A K N × Fin (K+1)

variable {A : Type} {K : ℕ} {N : ℕ → ℕ}

def sqMSwap (i : Fin (K+1)) :
    sqMBackground A K N × Fin (N i.val) ≃ sqMBackground A K N × Fin (N i.val) where
  toFun p := ((p.1.1,Function.update p.1.2 i p.2),p.1.2 i)
  invFun p := ((p.1.1,Function.update p.1.2 i p.2),p.1.2 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def sqMAt (A : Type) (K : ℕ) (N : ℕ → ℕ) (j : ℕ)
    (x : sqMBackground A K N × Fin (N j)) : sqMSample A K N :=
  if h : j ≤ K then
    ((sqMSwap (A:=A) (N:=N) (K:=K) ⟨j,Nat.lt_succ_of_le h⟩ x).1,⟨j,Nat.lt_succ_of_le h⟩)
  else (x.1,0)

lemma sqMAtLevel {i : ℕ} (h : i ≤ K) (x : sqMBackground A K N × Fin (N i)) :
    (sqMAt A K N i x).2.val = i := by simp [sqMAt,h]

lemma sqMAtValue (i : Fin (K+1)) (x : sqMBackground A K N × Fin (N i.val)) :
    (sqMAt A K N i.val x).1.1 = x.1.1 ∧ (sqMAt A K N i.val x).1.2 i = x.2 := by
  simp [sqMAt,sqMSwap,Nat.le_of_lt_succ i.isLt]

lemma sqMSampleAverage [Fintype A] (h : ∀ i ≤ K, 0 < N i) :
    sqMDisintegrate K (sqMAt A K N) := by
  intro F
  rw [sqMExpectSwap]
  refine expect_bij (fun i _ => i.val) (by intro i _; exact mem_range.mpr i.isLt) ?_
    (by intro i _ j _ h; exact Fin.ext h) ?_
  · intro i _
    have hi := Nat.le_of_lt_succ i.isLt
    have hpos : NeZero (N i.val) := ⟨(h i hi).ne'⟩
    let G : sqMBackground A K N × Fin (N i.val) → ℝ := fun x => F (x.1,i)
    have he : (𝔼 x, G x) = 𝔼 w, F (w,i) := by
      rw [sqMExpectPair]
      simp only [G,Fintype.expect_const]
    rw [←he]
    exact (Fintype.expect_equiv (sqMSwap i) _ G (fun x => by
      dsimp [sqMAt]
      rw [dif_pos hi])).symm
  · intro j hj
    exact ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
end



section
open Finset
open scoped Pointwise

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
variable {k N W V : ℕ}

lemma sqMPackLower {a : Fin k → G} {s : G} {A : Finset G}
    (hs : sqMSeparated s W A)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j)
    (hA : A ⊆ (sqMVec (Fin k) N).image (sqMForm a)) :
    A.card * (W+1) ≤ (sqMPacket a s N W).card := by
  rw [← card_range (W+1), ← card_product]
  apply card_le_card_of_injOn _ _ (sqMGridInj hs le_rfl ht)
  rintro ⟨x,j⟩ h
  obtain ⟨hx,hj⟩ := mem_product.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (hA hx)
  have := mem_range.mp hj
  exact sqMPacketSpec.mpr ⟨p, sqMVecSpec.mp hp, j, by rw [abs_le]; omega, by simp⟩

lemma sqMPackUpper {a : Fin k → G} {s : G} {A : Finset G}
    (f : G →+ H) (hw : W ≤ V)
    (hc : ∀ x ∈ (sqMVec (Fin k) N).image (sqMForm a), ∃ y ∈ A, sqMNear s W x y) :
    (sqMPacket (f ∘ a) (f s) N V).card ≤ A.card * (2*(3*V)+1) := by
  have hh : sqMPacket (f ∘ a) (f s) N V ⊆
      (A ×ˢ sqMInt (3*V)).image (fun p => f p.1 + p.2 • f s) := by
    intro x hx
    obtain ⟨p,hp,e,he,rfl⟩ := sqMPacketSpec.mp hx
    obtain ⟨y,hy,r,hr,hr'⟩ := hc _ (mem_image_of_mem _ (sqMVecSpec.mpr hp))
    refine mem_image.mpr ⟨(y,r+e),mem_product.mpr ⟨hy,sqMIntSpec.mpr ?_⟩,?_⟩
    · exact (abs_add_le _ _).trans (by omega)
    have hform : sqMForm (f ∘ a) p = f (sqMForm a p) := by
      change ∑ i, p i • f (a i) = f (∑ i, p i • a i)
      rw [map_sum]
      simp only [map_zsmul]
    rw [hform, sub_eq_iff_eq_add.mp hr', map_add, map_zsmul]
    dsimp
    rw [add_smul]
    abel
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [card_product,sqMIntCard]

lemma sqMVolProject (a : Fin k → G) (s : G) (N : ℕ) (f : G →+ H) (hw : W ≤ V)
    (ht : ∀ i j : ℕ, i ≤ W → j ≤ W → i • s = j • s → i=j) :
    sqMVol (f ∘ a) (f s) N V ≤ 6*sqMVol a s N W := by
  obtain ⟨A,hA,hsep,hc⟩ := sqMPack s W ((sqMVec (Fin k) N).image (sqMForm a))
  have hl := sqMPackLower hsep ht hA
  have hu := sqMPackUpper f hw hc
  have hl' : (A.card:ℝ) ≤ sqMVol a s N W := by
    refine (le_div_iff₀ (by positivity : 0 < (W:ℝ)+1)).mpr ?_
    exact_mod_cast hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 6))
  refine (div_le_iff₀ (by positivity : 0 < (V:ℝ)+1)).mpr ?_
  have hi : A.card * (2*(3*V)+1) ≤ 6*A.card*(V+1) := by
    rw [mul_comm 6, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast hu.trans hi
end





section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {A Ω : Type} [Fintype A] [Fintype Ω]
    {P : SqTrLaw} {f : P.ι → Ω → UnitAddCircle}
    {b : ∀ i, P.ι → X i →+ UnitAddCircle} {L : ∀ i, X i →+ ℤ}
    {e : ℕ → ℝ} {K R : ℕ} {W N : ℕ → ℕ} {q : ∀ i, A × Fin (N i) → Ω}
    {l : Ω → ℕ} {ψ : P.ι → A → ℝ} {φ : P.ι → Ω → ℝ} {δ : ℝ}

def sqMWindows (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle) {k : ℕ}
    (z : Fin k → P.ι) (ε : ℝ) (w : Ω) : Prop := ∀ t, ‖f (z t) w‖ ≤ ε

noncomputable def sqMWindowVol (P : SqTrLaw) (b : ∀ i, P.ι → X i →+ UnitAddCircle)
    (L : ∀ i, X i →+ ℤ) (e : ℕ → ℝ) (W : ℕ → ℕ) (R i : ℕ)
    {k : ℕ} (z : Fin k → P.ι) : ℝ :=
  sqMVol (b i ∘ z) (sqMLabel (L i) (e i)) (R^380) (W i)

structure sqMRestriction (P : SqTrLaw) (b : ∀ i, P.ι → X i →+ UnitAddCircle)
    (L : ∀ i, X i →+ ℤ) (e : ℕ → ℝ) (W : ℕ → ℕ) (K : ℕ) : Prop where
  onto : ∀ i ≤ K, Function.Surjective (L i)
  positive : ∀ i ≤ K, 0 < e i
  width : ∀ i ≤ K, (W i:ℝ)*e i < 1
  mono : ∀ i j : ℕ, i ≤ j → j ≤ K → W i ≤ W j
  compat : ∀ i j : ℕ, i ≤ j → j ≤ K →
    ∃ r : (X i →+ UnitAddCircle) →+ (X j →+ UnitAddCircle),
       r (sqMLabel (L i) (e i)) = sqMLabel (L j) (e j) ∧
       ∀ t ∈ P.good, r (b i t) = b j t

lemma sqMRestriction.estimate (h : sqMRestriction P b L e W K) (R : ℕ)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ K) {k : ℕ} {z : Fin k → P.ι}
    (hz : ∀ t, z t ∈ P.good) :
    sqMPopulation R (6 * sqMWindowVol P b L e W R i z) ≤
      sqMPopulation R (sqMWindowVol P b L e W R j z) := by
  obtain ⟨r,hr,hb⟩ := h.compat i j hi hj
  have he : r ∘ (b i ∘ z) = b j ∘ z := funext fun t => hb _ (hz t)
  have ht (i : ℕ) (h' : i ≤ K) :=
    sqMScalarInj (h.onto i h') (h.positive i h') (h.width i h')
  have hv := sqMVolProject (b i ∘ z) _ (R^380) r (h.mono i j hi hj) (ht i (hi.trans hj))
  rw [hr,he] at hv
  exact sqMPopulationMono (by positivity)
    (lt_of_lt_of_le zero_lt_one (sqMVolMin _ _ _ _ (ht j hj))) hv

structure sqMRate (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    (b : ∀ i, P.ι → X i →+ UnitAddCircle) (L : ∀ i, X i →+ ℤ) (e : ℕ → ℝ)
    (W : ℕ → ℕ) (R K : ℕ) {N : ℕ → ℕ} (q : ∀ i, A × Fin (N i) → Ω)
    (ψ : P.ι → A → ℝ) (δ : ℝ) : Prop where
  mass : ∀ i ≤ K, ∀ k ≤ 1100, ∀ z : Fin k → P.ι, (∀ t, z t ∈ P.good) →
    sqMIntervalMean (sqMOn ((sqMWindows P f z (2*δ)) ∘ q i) (fun _ => 1))
      (1/(R:ℝ)^2000) (sqMPopulation R (6 * sqMWindowVol P b L e W R i z))
  moment : ∀ i ≤ K, ∀ k ≤ 1100, ∀ z : Fin k → P.ι, (∀ t, z t ∈ P.good) →
    ∀ r ∈ P.good, ∀ t ∈ P.good,
    sqMIntervalMean (sqMOn ((sqMWindows P f z (2*δ)) ∘ q i)
      (fun x => (ψ r x.1 - ψ t x.1)^2)) (1/(R:ℝ)^2000)
      (sqMPopulation R (6 * sqMWindowVol P b L e W R i z) * (1/(R:ℝ)^958)^2)

lemma sqMRate.interval [Nonempty A] (h : sqMRate P f b L e W R K q ψ δ)
    (hres : sqMRestriction P b L e W K)
    (hr : 1 ≤ (R:ℝ)) (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) {i : ℕ} (hi : i ≤ K) :
    sqMLocalMoment P f ψ (b i) l (sqMLabel (L i) (e i)) i R (W i) (q i) δ := by
  intro k hk z hz r hr' t ht
  have he : sqMLayerEvent l i i (f ∘ z) (2*δ) ∘ q i = sqMWindows P f z (2*δ) ∘ q i := by
    funext w
    simp [sqMLayerEvent, sqMWindows,hl i hi]
  dsimp only
  rw [he]
  have hm := hres.estimate R le_rfl hi hz
  refine ⟨sqMIntervalMono (h.mass _ hi _ hk z hz) hm,
    sqMIntervalMono (h.moment _ hi _ hk z hz r hr' t ht) (mul_le_mul hm ?_ (sq_nonneg _) ?_)⟩
  · exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hr (by decide))) _
  · unfold sqMPopulation
    have := (sqMVolMin (b i ∘ z) _ (R^380) _ (sqMScalarInj (hres.onto i hi)
      (hres.positive i hi) (hres.width i hi)))
    unfold sqMVol
    positivity

end



section
open Finset
open scoped Classical BigOperators

variable {A U : Type} [Fintype A] [Fintype U] {N : ℕ}

def sqMSingleDraw (C : A × Fin N → Prop) (h : A → U) (δ B : ℝ) : Prop :=
  ∀ y, sqMIntervalMean (sqMOn (fun x => C x ∧ h x.1 = y) (fun _ => 1))
    δ (B * SqPrProb (fun x => h x = y))

lemma sqMWeightedReconstruct (h : A → U) (g : U → ℝ) :
    (∑ y, SqPrProb (fun x => h x = y) * g y) = 𝔼 x, g (h x) := by
  unfold SqPrProb
  simp only [expect_mul, ←expect_sum_comm]
  exact expect_congr rfl fun x _ => by simp

lemma sqMWeightedInterval {C : A × Fin N → Prop} {h : A → U} {δ B : ℝ}
    (hs : sqMSingleDraw C h δ B) {g : U → ℝ} (hg : ∀ y, 0 ≤ g y) :
    sqMIntervalMean (sqMOn C (fun x => g (h x.1))) δ (B * 𝔼 x, g (h x)) := by
  intro i j hh
  rw [← sqMWeightedReconstruct, mul_sum]
  have hi := sum_le_sum (s:=univ) (fun y _ =>
    mul_le_mul_of_nonneg_right (hs y i j hh) (hg y))
  simp only [mul_assoc,expect_mul,←expect_sum_comm] at hi
  refine le_trans (le_of_eq ?_) hi
  refine expect_congr rfl fun k _ => expect_congr rfl fun x _ => ?_
  by_cases hx : C (x,k)
  · simp [sqMOn,hx]
  · simp [sqMOn,hx]

lemma sqMUnweightedInterval [Nonempty A] {C : A × Fin N → Prop} {h : A → U} {δ B : ℝ}
    (hs : sqMSingleDraw C h δ B) :
    sqMIntervalMean (sqMOn C (fun _ => 1)) δ B := by
  simpa using (sqMWeightedInterval hs (g:=fun _ => 1) (fun _ => zero_le_one))

lemma sqMDrawEnergy {q : ℕ} (C : A × Fin N → Prop) (h : Fin q → A → U)
    {δ B σ : ℝ} (hB : 0 ≤ B)
    (hs : ∀ j, sqMSingleDraw C (h j) δ B) (v : U → ℝ)
    (hv : ∀ j, (𝔼 x, (v (h j x))^2) ≤ σ)
    (f : A → ℝ) (hf : ∀ x, f x = ∑ j, v (h j x)) :
    sqMIntervalMean (sqMOn C (fun x => (f x.1)^2)) δ (B * ((q:ℝ)^2*σ)) := by
  intro i k hh
  have he (j : Fin q) := sqMWeightedInterval (hs j) (g:=fun y => (v y)^2)
    (fun _ => sq_nonneg _) i k hh
  have hu := sum_le_sum (s:=univ) (fun j _ =>
    (he j).trans (mul_le_mul_of_nonneg_left (hv j) hB))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  simp only [← expect_sum_comm] at hu
  have hm := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) q)
  rw [show (q:ℝ)*(q*(B*σ)) = B*(q^2*σ) by ring] at hm
  refine le_trans ?_ hm
  simp only [mul_expect]
  refine expect_le_expect fun l _ => expect_le_expect fun x _ => ?_
  by_cases hc : C (x,l)
  · simp only [sqMOn,hc,if_true,hf]
    simpa using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => v (h j x)))
  · simp [sqMOn,hc]
end



section
open Finset
open scoped Classical BigOperators

variable {U E : Type} [Fintype U] [Fintype E] {q N : ℕ}

abbrev sqMDraws (U E : Type) (q : ℕ) := (Fin q → U) × E

def sqMChange (j : Fin q) (y : U) (x : sqMDraws U E q) : sqMDraws U E q :=
  (Function.update x.1 j y, x.2)

def sqMInterchange (j : Fin q) :
    sqMDraws U E q × U ≃ sqMDraws U E q × U where
  toFun p := (sqMChange j p.2 p.1, p.1.1 j)
  invFun p := (sqMChange j p.2 p.1, p.1.1 j)
  left_inv := by intro p; simp [sqMChange]
  right_inv := by intro p; simp [sqMChange]

lemma sqMChangeOrbit [Nonempty U] (j : Fin q) (y : U) (F : sqMDraws U E q → ℝ) :
    (𝔼 x, if x.1 j = y then F x else 0) =
      (𝔼 x, F (sqMChange j y x)) * SqPrProb (fun u : U => u=y) := by
  let G := fun p : sqMDraws U E q × U => if p.1.1 j = y then F p.1 else 0
  have hh := Fintype.expect_equiv (sqMInterchange (U:=U) (E:=E) j)
    (fun p => F (sqMChange j y p.1) * (if p.2=y then (1:ℝ) else 0))
    G (by
      intro p
      simp only [G,sqMInterchange,Equiv.coe_fn_mk,sqMChange,Function.update_self]
      by_cases h : p.2=y <;> simp [h])
  rw [sqMExpectPair (Ω:=sqMDraws U E q) (Λ:=U),sqMExpectPair (Ω:=sqMDraws U E q) (Λ:=U)] at hh
  simp only [G,Fintype.expect_const,← mul_expect] at hh
  rw [expect_mul]
  exact hh.symm

lemma sqMChangeUniform [Nonempty U] [Nonempty E] (j : Fin q) (F : U → ℝ) :
    (𝔼 x : sqMDraws U E q, F (x.1 j)) = 𝔼 y, F y := by
  have h := Fintype.expect_equiv (sqMInterchange (U:=U) (E:=E) j)
    (fun p => F (p.1.1 j)) (fun p => F p.2) (fun _ => rfl)
  rw [sqMExpectPair (Ω:=sqMDraws U E q) (Λ:=U),sqMExpectPair (Ω:=sqMDraws U E q) (Λ:=U)] at h
  simpa using h

lemma sqMChangeRate [Nonempty U] [Nonempty E]
    {C : sqMDraws U E q × Fin N → Prop} {δ B : ℝ} (j : Fin q)
    (h : ∀ y, sqMIntervalMean
      (sqMOn (fun p => C (sqMChange j y p.1,p.2)) (fun _ => 1)) δ B) :
    sqMSingleDraw C (fun x => x.1 j) δ B := by
  intro y i k hh
  have he : SqPrProb (fun x : sqMDraws U E q => x.1 j = y) =
      SqPrProb (fun u : U => u = y) := sqMChangeUniform j (fun u => if u=y then 1 else 0)
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (h y i k hh) (SqPrProb_nonneg _))
  rw [expect_mul]
  refine expect_congr rfl fun z _ => ?_
  refine Eq.trans ?_ (sqMChangeOrbit j y (fun x => if C (x,z) then 1 else 0))
  exact expect_congr rfl fun x _ => by by_cases h' : x.1 j = y <;> simp [h',sqMOn]
end


section
open Finset

open scoped Classical BigOperators

variable {A W : Type} {q B K : ℕ} {N Q R : ℕ → ℕ} {v : Fin (K+1) → ℕ}

abbrev SqAnUnused (K : ℕ) (N : ℕ → ℕ) := (i : Fin (K+1)) → Fin (N i.val)

abbrev SqAnSample (A : Type) (q B K : ℕ) (N : ℕ → ℕ) :=
  sqMSample (Fin q → SqMdDraw A B) K N


abbrev SqAnSampleMap (A : Type) (q B : ℕ)
    (hN : ∀ i : Fin (K+1), N i.val = SqAnDigits Q R v i) :
    SqAnSample A q B K N ≃ SqAnPop A (Fin q) (SqAnLevelDraw Q R v) B :=
  SqAnPermute A (Fin q) B (N:=fun i : Fin (K+1) => N i.val) hN

theorem SqAnSample_probability [Fintype W] [DecidableEq W] [Fintype A]
    (hN : ∀ i : Fin (K+1), N i.val = SqAnDigits Q R v i)
    (P : (W → SqAnPop A (Fin q) (SqAnLevelDraw Q R v) B) → Prop) :
    SqAnProb (fun x : W → SqAnSample A q B K N =>
      P (fun i => SqAnSampleMap A q B hN (x i))) = SqAnProb P :=
  SqAnPermute_probability (N:=fun i : Fin (K+1) => N i.val) hN P

theorem SqAnSample_at (hN : ∀ i : Fin (K+1), N i.val = SqAnDigits Q R v i)
    (i : Fin (K+1))
    (w : sqMDraws (SqMdDraw A B) (SqAnUnused K N) q × Fin (N i.val)) :
    let x := SqAnSampleMap A q B hN (sqMAt _ K N i.val w)
    x.1 = w.1.1 ∧ x.2.1 = i ∧ (x.2.2 i).val = w.2.val := by
  obtain ⟨hl,hr⟩ := sqMAtValue (A:=Fin q → SqMdDraw A B) i w
  exact ⟨hl,Fin.ext (sqMAtLevel (N:=N) (Nat.le_of_lt_succ i.isLt) w),congrArg Fin.val hr⟩

theorem SqAnSample_at_raw (hN : ∀ i : Fin (K+1), N i.val = SqAnDigits Q R v i)
    (i : Fin (K+1))
    (w : sqMDraws (SqMdDraw A B) (SqAnUnused K N) q × Fin (N i.val)) :
    SqAnRawScalar Q R v (SqAnSampleMap A q B hN (sqMAt _ K N i.val w)).2 =
      (R (v i):ℤ) + (w.2.val * Q (v i):ℕ) := by
  obtain ⟨_,hl,hr⟩ := SqAnSample_at hN i w
  unfold SqAnRawScalar SqAnProgression
  rw [hl,hr]; rfl

theorem SqAnSample_at_value {G : Type*} [AddCommGroup G] [Fintype A]
    (hN : ∀ i : Fin (K+1), N i.val = SqAnDigits Q R v i)
    (i : Fin (K+1)) (U : A → G) (z : G)
    (w : sqMDraws (SqMdDraw A B) (SqAnUnused K N) q × Fin (N i.val)) :
    let x := SqAnSampleMap A q B hN (sqMAt _ K N i.val w)
    SqAnDot (SqAnWord x.1) U + SqAnRawScalar Q R v x.2 • z =
      R (v i) • z + SqMdEval U w.1.1 + w.2.val • (Q (v i) • z) := by
  dsimp only
  rw [SqAnSample_at_raw,(SqAnSample_at hN i w).1,SqAnWord_eval,add_smul,
    natCast_zsmul,natCast_zsmul,mul_smul]
  abel

end


section
open Finset

open scoped Classical BigOperators



structure SqAnTower where
  t : ℕ
  J : ℕ
  K : ℕ
  F : ℕ
  base : ℕ
  cut : ℕ

abbrev SqAnTower.L (T : SqAnTower) := T.K+1
def SqAnTower.V (T : SqAnTower) := T.J*T.L
def SqAnTower.level (T : SqAnTower) (j i : ℕ) := j*T.L+i
def SqAnTower.endLevel (T : SqAnTower) (j : ℕ) := (j+1)*T.L
def SqAnTower.index (T : SqAnTower) (j : ℕ) (i : Fin T.L) := T.level j i.val
def SqAnTower.Q (T : SqAnTower) := sqMSteps T.base T.cut
def SqAnTower.R (T : SqAnTower) := SqAnLevelScales T.Q T.V (T.t^T.F)
def SqAnTower.ratio (T : SqAnTower) (i l : ℕ) := T.Q l/T.Q i
def SqAnTower.exponent (T : SqAnTower) (i : ℕ) := T.F*SqAnLevelPower T.V i
def SqAnTower.start (T : SqAnTower) (i : ℕ) :=
  SqMdStart (T.Q T.V) (T.Q i) T.t (T.exponent i)
def SqAnTower.N (T : SqAnTower) (j i : ℕ) := T.start (T.level j i)+1

variable {T : SqAnTower} {i j k l s : ℕ}

theorem SqAnTower.level_lt (T : SqAnTower) (j : ℕ) (hi : i ≤ T.K) :
    T.level j i < T.endLevel j := by
  rw [SqAnTower.level,SqAnTower.endLevel,add_mul,one_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le hi) _

theorem SqAnTower.end_le (hj : j < T.J) : T.endLevel j ≤ T.V :=
  Nat.mul_le_mul_right _ hj

theorem SqAnTower.index_lt (T : SqAnTower) (j : ℕ) (i : Fin T.L) :
    T.index j i < T.endLevel j := T.level_lt j (Nat.le_of_lt_succ i.isLt)

theorem SqAnTower.index_valid (hj : j < T.J) (i : Fin T.L) : T.index j i < T.V :=
  (T.index_lt j i).trans_le (SqAnTower.end_le hj)

theorem SqAnTower.before (T : SqAnTower) (hj : j < k) (i : ℕ) :
    T.endLevel j ≤ T.level k i :=
  (Nat.mul_le_mul_right T.L hj).trans (Nat.le_add_right _ _)

theorem SqAnTower.index_mono (T : SqAnTower) (j : ℕ) (i l : Fin T.L) :
    T.index j i ≤ T.index j l ↔ i ≤ l := by
  exact Nat.add_le_add_iff_left

theorem SqAnTower.index_injective (T : SqAnTower) (j : ℕ) : Function.Injective (T.index j) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel he)

theorem SqAnTower.Q_zero (T : SqAnTower) : T.Q 0 = 1 := sqMSteps_zero _ _

theorem SqAnTower.Q_pos (T : SqAnTower) (i : ℕ) : 0 < T.Q i := sqMSteps_pos _ _ _

theorem SqAnTower.Q_dvd (T : SqAnTower) (h : i ≤ l) : T.Q i ∣ T.Q l := sqMSteps_dvd _ _ h

theorem SqAnTower.Q_succ (T : SqAnTower) (i : ℕ) :
    T.Q (i+1) = T.Q i * sqMJump T.base T.cut i := sqMSteps_succ _ _ _

theorem SqAnTower.Q_coprime (h : SqTwRough T.cut k) (hb : T.base ≤ T.cut) (i : ℕ) :
    (T.Q i).Coprime k := sqMSteps_coprime h hb i

theorem SqAnTower.ratio_mul (T : SqAnTower) (h : i ≤ l) :
    T.Q i * T.ratio i l = T.Q l := Nat.mul_div_cancel' (T.Q_dvd h)

theorem SqAnTower.ratio_pos (T : SqAnTower) (h : i ≤ l) : 0 < T.ratio i l :=
  SqMdStart_one (T.Q_pos l) (T.Q_dvd h)

theorem SqAnTower.ratio_refl (T : SqAnTower) (i : ℕ) : T.ratio i i = 1 :=
  Nat.div_self (T.Q_pos _)

theorem SqAnTower.ratio_chain (T : SqAnTower) (hs : s ≤ i) (hi : i ≤ l) :
    T.ratio s l = T.ratio s i * T.ratio i l := by
  apply Nat.eq_of_mul_eq_mul_left (T.Q_pos s)
  rw [T.ratio_mul (hs.trans hi),← mul_assoc,T.ratio_mul hs,T.ratio_mul hi]

theorem SqAnTower.ratio_step (T : SqAnTower) (i l : ℕ) :
    SqAnSteps T.Q i l = T.ratio i (i+l) := rfl

theorem SqAnTower.ratio_end (T : SqAnTower) (hi : i ≤ T.V) :
    SqAnSteps T.Q i (T.V-i) = T.ratio i T.V := by
  rw [T.ratio_step,Nat.add_sub_of_le hi]

theorem SqAnTower.R_eq (T : SqAnTower) (i : ℕ) :
    T.R i = T.Q T.V * T.t^T.exponent i := by
  rw [SqAnTower.R,SqAnLevelScales,SqAnTower.exponent,pow_mul]

theorem SqAnTower.start_mul (hi : i ≤ T.V) : T.Q i*T.start i = T.R i :=
  (SqMdStart_mul (T.Q_dvd hi) _ _).trans (T.R_eq i).symm

theorem SqAnTower.start_eq (hi : i ≤ T.V) : T.R i/T.Q i = T.start i := by
  rw [← SqAnTower.start_mul hi,Nat.mul_div_cancel_left _ (T.Q_pos _)]

theorem SqAnTower.exponent_ge (hi : i < T.V) : 2*T.F ≤ T.exponent i := by
  rw [SqAnTower.exponent,SqAnLevelPower,ite_eq_right hi.ne,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem SqAnTower.N_pos (T : SqAnTower) (j i : ℕ) : 0 < T.N j i := Nat.succ_pos _

theorem SqAnTower.digits (hj : j < T.J) (i : Fin T.L) :
    T.N j i.val = SqAnDigits T.Q T.R (T.index j) i := by
  rw [SqAnDigits,SqAnTower.start_eq (SqAnTower.index_valid hj i).le]
  rfl

end


section
open Finset

open scoped Classical BigOperators

abbrev SqAnTower.Sample (T : SqAnTower) (A : Type) (q B j : ℕ) :=
  SqAnSample A q B T.K (T.N j)

abbrev SqAnTower.localStep (T : SqAnTower) (j : ℕ) (i : Fin T.L) := T.Q (T.index j i)
abbrev SqAnTower.localPower (T : SqAnTower) (j : ℕ) (i : Fin T.L) := T.exponent (T.index j i)
abbrev SqAnTower.localOrigin (T : SqAnTower) (j m : ℕ) :=
  SqMdOrigin (T.Q T.V) T.t m (T.localStep j) (T.localPower j)
abbrev SqAnTower.localRatio (T : SqAnTower) (j : ℕ) (i : Fin T.L) :=
  T.ratio (T.index j i) T.V

def SqAnTower.localLabel (T : SqAnTower) (j m : ℕ) {A : Type} {q B : ℕ}
    (ρ : A → ℤ) (i : Fin T.L) (w : T.Sample A q B j) : ℤ :=
  SqMdLocal (SqMdRep ρ m) m (T.localRatio j) (T.localOrigin j m)
    (SqMdObserve (N:=SqMdSteps (T.Q T.V) T.t (T.localStep j) (T.localPower j))) i w

variable {T : SqAnTower} {j m q B : ℕ} {A : Type}

theorem SqAnTower.localStep_dvd (T : SqAnTower) (hj : j < T.J) (i : Fin T.L) :
    T.localStep j i ∣ T.Q T.V := T.Q_dvd (SqAnTower.index_valid hj i).le

theorem SqAnTower.localPower_ge (T : SqAnTower) (hj : j < T.J) (i : Fin T.L) :
    2*T.F ≤ T.localPower j i := SqAnTower.exponent_ge (SqAnTower.index_valid hj i)

theorem SqAnTower.localLabel_pos (T : SqAnTower) (hj : j < T.J) (hm : 0 < m)
    (ht : 2 ≤ T.t) (hF : 2 ≤ T.F) (hq : q ≤ T.t) (hB : B ≤ T.t)
    (ρ : A → ℤ) (i : Fin T.L) (w : T.Sample A q B j) :
    0 < T.localLabel j m ρ i w := by
  refine SqMdLocal_tower (I:=Fin q) (B:=B) (s:=T.localPower j) hm
    (T.Q_pos T.V) (T.localStep_dvd hj) ht ?_ ?_ hB ρ i w
  · intro l
    have := T.localPower_ge hj l
    omega
  rw [Fintype.card_fin]; exact hq

theorem SqAnTower.localLabel_eq (T : SqAnTower) (j m : ℕ) (ρ : A → ℤ)
    (i : Fin T.L) (w : T.Sample A q B j) :
    T.localLabel j m ρ i w =
      (m:ℤ)*T.start (T.index j i) + (T.localRatio j i:ℤ) * SqMdEval (SqMdRep ρ m) w.1.1 +
        (m:ℤ)*(w.1.2 i).val := rfl

theorem SqAnTower.localLabel_mul (T : SqAnTower) (hj : j < T.J) (m : ℕ) (ρ : A → ℤ)
    (i : Fin T.L) (w : T.Sample A q B j) :
    (T.localStep j i:ℤ)*T.localLabel j m ρ i w =
      (m:ℤ)*((T.R (T.index j i):ℤ) + (T.localStep j i:ℤ)*(w.1.2 i).val) +
      (T.Q T.V:ℤ)*SqMdEval (SqMdRep ρ m) w.1.1 := by
  have he : T.localStep j i*T.start (T.index j i) = T.R (T.index j i) :=
    SqAnTower.start_mul (SqAnTower.index_valid hj i).le
  have hu : T.localStep j i*T.localRatio j i = T.Q T.V :=
    T.ratio_mul (SqAnTower.index_valid hj i).le
  rw [T.localLabel_eq,← he,← hu,Nat.cast_mul,Nat.cast_mul]
  ring

theorem SqAnTower.localN (T : SqAnTower) (j : ℕ) :
    (fun i : Fin T.L => T.N j i.val) =
      SqMdSteps (T.Q T.V) T.t (T.localStep j) (T.localPower j) := rfl

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {m q r d H : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ}

abbrev sqMCode (h : SqTwKills A m ρ) (q : ℕ) := ↥(sqMPull (SqTwProjection h) q)

abbrev sqMCodeL (h : SqTwKills A m ρ) (q : ℕ) := sqMPullL (SqTwProjection h) q
abbrev sqMCodeY (h : SqTwKills A m ρ) (q : ℕ) := sqMPullY (SqTwProjection h) q

lemma sqMCode_rough (h : SqTwLocal A m H ρ) (hq : Nat.Coprime q m) :
    SqTwRough H (Nat.card (sqMCodeL h.kills q).ker) := by
  rw [Nat.card_congr (sqMPullKernel _ hq)]
  exact SqTwLocal_kernel h

lemma sqMCode_surjective (h : SqTwLocal A m H ρ) (hq : Nat.Coprime q m) :
    Function.Surjective (sqMCodeL h.kills q) :=
  sqMPullL_surj (SqTwProjection_surjective h.kills h.pos h.primitive) hq

lemma sqMRep_zmod (ρ : J → ℤ) (m : ℕ) (j : J) : (SqMdRep ρ m j:ZMod m) = (ρ j:ZMod m) := by
  have he := congrArg (fun z : ℤ => (z:ZMod m)) (Int.emod_add_mul_ediv (ρ j) (m:ℤ))
  simpa [SqMdRep] using he

lemma sqMCode_eval (h : SqTwKills A m ρ) (w : J → ℤ) :
    SqTwProjection h (Submodule.Quotient.mk w) = ((w ⬝ᵥ SqMdRep ρ m:ℤ):ZMod m) := by
  simp [SqTwProjection_apply,SqTwEval_apply,dotProduct,sqMRep_zmod]

def sqMCodeMap (h : SqTwKills A m ρ) (q : ℕ) :
    ((J → ℤ) × ℤ) →+ sqMCode h q where
  toFun p := ⟨(Submodule.Quotient.mk p.1,(q:ℤ)*(p.1 ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*p.2),by
    change (((q:ℤ)*(p.1 ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*p.2:ℤ):ZMod m) =
      (q:ZMod m)*SqTwProjection h (Submodule.Quotient.mk p.1)
    rw [sqMCode_eval h]
    simp⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    simp [add_dotProduct]
    ring

lemma sqMCodeMap_label (h : SqTwKills A m ρ) (q : ℕ) (w : J → ℤ) (z : ℤ) :
    sqMCodeL h q (sqMCodeMap h q (w,z)) = (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z := rfl

lemma sqMCodeMap_surj (h : SqTwKills A m ρ) (q : ℕ) :
    Function.Surjective (sqMCodeMap h q) := by
  rintro ⟨⟨x,n⟩,hx⟩
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (SqTwRows A) x
  change (n:ZMod m) = (q:ZMod m)*SqTwProjection h (Submodule.Quotient.mk w) at hx
  rw [sqMCode_eval] at hx
  have hv : (m:ℤ) ∣ n - (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hx,sub_self]
  obtain ⟨z,hz⟩ := hv
  refine ⟨(w,z),Subtype.ext (Prod.ext rfl ?_)⟩
  change (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z = n
  linarith

def sqMCodeU (h : SqTwKills A m ρ) (q : ℕ) (j : J) : sqMCode h q :=
  sqMCodeMap h q (Pi.single j 1,0)

lemma sqMCodeU_label (h : SqTwKills A m ρ) (q : ℕ) (j : J) :
    sqMCodeL h q (sqMCodeU h q j) = (q:ℤ)*SqMdRep ρ m j := by
  simp [sqMCodeU,sqMCodeMap_label,single_dotProduct]

lemma sqMCodeMap_y (h : SqTwKills A m ρ) (q : ℕ) :
    sqMCodeMap h q (0,1) = sqMCodeY h q := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change (q:ℤ)*((0:J → ℤ) ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*1 = m
  simp

end


section
open Finset Matrix
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {m q r d : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {G : Type} [AddCommGroup G]

lemma sqMCodeMap_form (h : SqTwKills A m ρ) (q : ℕ) (w : J → ℤ) (z : ℤ) :
    sqMCodeMap h q (w,z) = SqAnDot w (sqMCodeU h q) + z • sqMCodeY h q := by
  rw [SqAnDot, ← sqMCodeMap_y]
  unfold sqMCodeU
  simp only [← map_zsmul, ← map_sum, ← map_add]
  apply congrArg
  ext i
  · simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
  · simp [Prod.snd_sum]

lemma sqMCodeMap_zero (h : SqTwKills A m ρ) (q : ℕ) (w : J → ℤ) (z : ℤ) :
    sqMCodeMap h q (w,z) = 0 ↔
      w ∈ SqTwRows A ∧ (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z = 0 := by
  rw [← Subtype.val_inj]
  change ((Submodule.Quotient.mk w : SqTwQuot A),
    (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z) = (0,0) ↔ _
  rw [Prod.mk.injEq,Submodule.Quotient.mk_eq_zero]

lemma sqMMapDot (f : G →+ UnitAddCircle) (w : J → ℤ) (u : J → G) :
    f (SqAnDot w u) = SqAnDot w (f ∘ u) := by
  simp [SqAnDot,map_zsmul]

lemma sqMCodeMap_char (h : SqTwKills A m ρ) (q : ℕ)
    (a : sqMCode h q →+ UnitAddCircle) (w : J → ℤ) (z : ℤ) :
    a (sqMCodeMap h q (w,z)) = SqAnDot w (a ∘ sqMCodeU h q) + z • a (sqMCodeY h q) := by
  rw [sqMCodeMap_form,map_add,sqMMapDot,map_zsmul]

lemma sqMCodeMap_injective (h : SqTwKills A m ρ) (q : ℕ)
    (a b : sqMCode h q →+ UnitAddCircle)
    (hU : ∀ i, a (sqMCodeU h q i) = b (sqMCodeU h q i))
    (hY : a (sqMCodeY h q) = b (sqMCodeY h q)) : a = b := by
  have he : a ∘ sqMCodeU h q = b ∘ sqMCodeU h q := funext hU
  apply AddMonoidHom.ext
  intro x
  obtain ⟨⟨w,z⟩,rfl⟩ := sqMCodeMap_surj h q x
  rw [sqMCodeMap_char,sqMCodeMap_char,he,hY]

lemma sqMCodeMap_inc (h : SqTwKills A m ρ) (he : q = d*r) (w : J → ℤ) (z : ℤ) :
    sqMPullInc (SqTwProjection h) he (sqMCodeMap h r (w,z)) =
      sqMCodeMap h q (w,(d:ℤ)*z) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change (d:ℤ)*((r:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z) =
    (q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*(d*z)
  rw [he,Nat.cast_mul]
  ring

lemma sqMCodeU_inc (h : SqTwKills A m ρ) (he : q = d*r) (j : J) :
    sqMPullInc (SqTwProjection h) he (sqMCodeU h r j) = sqMCodeU h q j := by
  rw [sqMCodeU,sqMCodeU,sqMCodeMap_inc,mul_zero]

end




section


def SqMxHeight (k R : ℕ) : ℤ := (k.factorial : ℤ) * (R : ℤ) ^ k

theorem SqMxDetBound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {R : ℕ} (hR : ∀ i j, |A i j| ≤ (R : ℤ)) :
    |A.det| ≤ SqMxHeight (Fintype.card ι) R := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (R : ℤ) ^ Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, Int.cast_id, hsign, one_mul, Finset.abs_prod]
      simpa using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |A (σ i) i|)
          (g := fun _ => (R : ℤ)) (fun _ _ => abs_nonneg _) (fun i _ => hR _ _))
    _ = _ := by simp [SqMxHeight, Fintype.card_perm]



def SqMxFrame {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) (H D : ℤ)
    (w : ι → ι → ℤ) (a : (ι → ℤ) → ι → ℤ) : Prop :=
  D ≠ 0 ∧ |D| ≤ H ∧ (∀ j, w j ∈ S) ∧
  ∀ x ∈ S, (∀ j, |a x j| ≤ |D|) ∧ D • x = ∑ j, (a x j) • w j




theorem SqMxMaximalColumns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℤ)) :
    ∃ A : Matrix ι ι ℤ, A.det ≠ 0 ∧
      (∀ j, A.col j ∈ S ∨ ∃ i, A.col j = (1 : Matrix ι ι ℤ).col i) ∧
      ∀ x ∈ S, ∀ j, |A.cramer x j| ≤ |A.det| ∧ (A.col j ∉ S → A.cramer x j = 0) := by
  classical
  let U := S ∪ Finset.univ.image (1 : Matrix ι ι ℤ).col
  let V := (Fintype.piFinset (fun _ : ι => U)).image (fun c => (Matrix.of c).transpose)
  have memV (M : Matrix ι ι ℤ) : M ∈ V ↔ ∀ j, M.col j ∈ U := by
    constructor
    · intro hm
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
      exact Fintype.mem_piFinset.mp hc
    · intro h
      exact Finset.mem_image.mpr ⟨M.col, Fintype.mem_piFinset.mpr h, rfl⟩
  let T := V.filter (fun M => M.det ≠ 0)
  have ht : T.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨(memV _).mpr ?_, by simp⟩⟩
    exact fun j => Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let good := fun M : Matrix ι ι ℤ => Finset.univ.filter (fun j => M.col j ∈ S)
  obtain ⟨A₀, hA₀, hm⟩ := T.exists_max_image (fun M => (good M).card) ht
  let T' := T.filter (fun M => (good M).card = (good A₀).card)
  obtain ⟨A, hA, hmax⟩ := T'.exists_max_image (fun M => |M.det|)
    ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, rfl⟩⟩
  obtain ⟨hAT, hcard⟩ := Finset.mem_filter.mp hA
  obtain ⟨hAV, hdet⟩ := Finset.mem_filter.mp hAT
  have hc := (memV A).mp hAV
  refine ⟨A, hdet, ?_, ?_⟩
  · intro j
    rcases Finset.mem_union.mp (hc j) with h | h
    · exact Or.inl h
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨i, he.symm⟩
  intro x hx j
  let M := A.updateCol j x
  have hxj : M.col j = x := funext fun _ => Matrix.updateCol_self
  have hxk (k : ι) (hk : k ≠ j) : M.col k = A.col k := funext fun _ => Matrix.updateCol_ne hk
  rw [Matrix.cramer_apply]
  by_cases hd : M.det = 0
  · change |M.det| ≤ _ ∧ (_ → M.det = 0)
    exact ⟨by rw [hd, abs_zero]; exact abs_nonneg _, fun _ => hd⟩
  have hMT : M ∈ T := by
    refine Finset.mem_filter.mpr ⟨(memV _).mpr ?_, hd⟩
    intro k
    by_cases hk : k = j
    · rw [hk, hxj]
      exact Finset.mem_union.mpr (Or.inl hx)
    · rw [hxk k hk]
      exact hc k
  have hsub : good A ⊆ good M := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases he : k = j
    · rwa [he, hxj]
    · rw [hxk k he]
      exact (Finset.mem_filter.mp hk).2
  have heq : good A = good M := Finset.eq_of_subset_of_card_le hsub
    ((hm M hMT).trans (le_of_eq hcard.symm))
  have hMT' : M ∈ T' := Finset.mem_filter.mpr ⟨hMT, (congrArg Finset.card heq.symm).trans hcard⟩
  have hgood : j ∈ good A := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hxj]⟩
  exact ⟨hmax M hMT', fun h => (h (Finset.mem_filter.mp hgood).2).elim⟩


theorem SqMxFrameExists {ι : Type*} [Fintype ι] {S : Finset (ι → ℤ)} (hne : S.Nonempty)
    {R : ℕ} (hR : 1 ≤ R) (hS : ∀ x ∈ S, ∀ j, |x j| ≤ (R : ℤ)) :
    ∃ (D : ℤ) (w : ι → ι → ℤ) (a : (ι → ℤ) → ι → ℤ),
      SqMxFrame S (SqMxHeight (Fintype.card ι) R) D w a := by
  classical
  obtain ⟨b, hb⟩ := hne
  obtain ⟨A, hd, hc, hu⟩ := SqMxMaximalColumns S
  let w (j : ι) := if A.col j ∈ S then A.col j else b
  refine ⟨A.det, w, A.cramer, hd, SqMxDetBound A ?_, ?_, ?_⟩
  · intro i j
    rcases hc j with h | ⟨l, hl⟩
    · exact hS _ h i
    · change |A.col j i| ≤ _
      rw [hl, Matrix.col_apply, Matrix.one_apply]
      split <;> simp
      omega
  · intro j
    by_cases h : A.col j ∈ S
    · simp [w, h]
    · simpa [w, h] using hb
  intro x hx
  refine ⟨fun j => (hu x hx j).1, ?_⟩
  rw [← Matrix.mulVec_cramer]
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A.col j ∈ S
  · simp [w, h, mul_comm]
  · simp [(hu x hx j).2 h]

end




section

theorem SqMxIntegralNear {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  apply Int.abs_lt_one_iff.mp
  exact_mod_cast hz



theorem SqMxGraphExact {ι G : Type*} [Fintype ι] [AddCommGroup G]
    {D H : ℤ} {w : ι → G} {x : G} {a : ι → ℤ}
    (hrel : D • x = ∑ j, a j • w j)
    (hd : |D| ≤ H) (ha : ∀ j, |a j| ≤ H)
    (p : G → ℤ) (b : G →+ ℝ) {E : ℝ} (_hE : 0 ≤ E)
    (hsmall : ((Fintype.card ι : ℝ) + 1) * (H : ℝ) * E < 1)
    (hx : |(p x : ℝ) - b x| ≤ E) (hw : ∀ j, |(p (w j) : ℝ) - b (w j)| ≤ E) :
    D * p x = ∑ j, a j * p (w j) := by
  have hlin := congrArg b hrel
  simp only [map_zsmul, map_sum, zsmul_eq_mul] at hlin
  apply sub_eq_zero.mp
  apply SqMxIntegralNear
  have heq : ((D * p x - ∑ j, a j * p (w j) : ℤ) : ℝ) =
      (D : ℝ) * ((p x : ℝ) - b x) -
      ∑ j, (a j : ℝ) * ((p (w j) : ℝ) - b (w j)) := by
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hlin]
    ring
  rw [heq]
  refine (abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ hsmall)
  have bound {u : ℤ} {e : ℝ} (hu : |u| ≤ H) (he : |e| ≤ E) :
      |(u : ℝ) * e| ≤ (H : ℝ) * E := by
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hu) he (abs_nonneg _) (by
      have hh := (abs_nonneg u).trans hu
      exact_mod_cast hh)
  calc
    _ ≤ (H : ℝ) * E + ∑ _j : ι, (H : ℝ) * E := add_le_add (bound hd hx) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => bound (ha j) (hw j)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring



theorem SqMxFrameGraph {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℤ)} {D H : ℤ} {w : ι → ι → ℤ} {a : (ι → ℤ) → ι → ℤ}
    (hf : SqMxFrame S H D w a)
    (p : (ι → ℤ) → ℤ) (b : (ι → ℤ) →+ ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hsmall : ((Fintype.card ι : ℝ) + 1) * (H : ℝ) * E < 1)
    (hp : ∀ x ∈ S, |(p x : ℝ) - b x| ≤ E) :
    ∀ x ∈ S, D • (x, p x) = ∑ j, a x j • (w j, p (w j)) := by
  intro x hx
  obtain ⟨hac, hr⟩ := hf.2.2.2 x hx
  apply Prod.ext
  · rw [Prod.smul_fst, Prod.fst_sum]
    exact hr
  · simp only [Prod.smul_snd, Prod.snd_sum, smul_eq_mul]
    exact SqMxGraphExact hr hf.2.1 (fun j => (hac j).trans hf.2.1) p b hE hsmall
      (hp x hx) (fun j => hp _ (hf.2.2.1 j))

theorem SqMxSubtractRelations {ι G : Type*} [Fintype ι] [AddCommGroup G]
    {D : ℤ} {w : ι → G} {x y : G} {a a' : ι → ℤ}
    (hx : D • x = ∑ j, a j • w j) (hy : D • y = ∑ j, a' j • w j) :
    D • (x - y) = ∑ j, (a j - a' j) • w j := by
  simp only [smul_sub, hx, hy, sub_smul, Finset.sum_sub_distrib]



theorem SqMxScaleBound {ι : Type*} [Fintype ι] {D : ℤ} (hd : D ≠ 0)
    {a : ι → ℤ} {v L z : ℝ} {w : ι → ℝ} (hv : 0 ≤ v) (_hL : 0 ≤ L)
    (ha : ∀ j, |(a j : ℝ)| ≤ v * |(D : ℝ)|)
    (hw : ∀ j, |w j| ≤ L) (he : (D : ℝ) * z = ∑ j, (a j : ℝ) * w j) :
    |z| ≤ (Fintype.card ι : ℝ) * v * L := by
  have hdp : 0 < |(D : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  apply (mul_le_mul_iff_right₀ hdp).mp
  calc
    _ = |∑ j, (a j : ℝ) * w j| := by rw [← abs_mul, he]
    _ ≤ ∑ j, |(a j : ℝ) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, v * |(D : ℝ)| * L := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (ha j) (hw j) (abs_nonneg _) (mul_nonneg hv hdp.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem SqMxScaleInt {ι : Type*} [Fintype ι] {D : ℤ} (hd : D ≠ 0)
    {a : ι → ℤ} {v L : ℝ} {z : ι → ℤ} {w : ι → ι → ℤ} (hv : 0 ≤ v) (hL : 0 ≤ L)
    (ha : ∀ j, |(a j : ℝ)| ≤ v * |(D : ℝ)|)
    (he : D • z = ∑ j, a j • w j) (i : ι) (hw : ∀ j, |(w j i : ℝ)| ≤ L) :
    |(z i : ℝ)| ≤ (Fintype.card ι : ℝ) * v * L := by
  apply SqMxScaleBound hd hv hL ha hw
  have hei := congrFun he i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hei
  exact_mod_cast hei

end
