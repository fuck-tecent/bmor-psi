import Mathlib

-- 来源：Alon Amit 等，https://github.com/alonamit1729/fusible-numbers
-- 外部提交：058943dac2b911e2519eb15db0174b6f141bd8ac。原仓库未提供独立许可文件。
-- 以下保留公开证明的完整依赖，末尾给出平台命题的等价转换。

-- 模块 Pilot.Digit











namespace Pilot.Digit

def bit : Nat → Rat
  | 0 => 1
  | n + 1 => bit n / 2

def value : List Nat → Rat
  | [] => 0
  | d :: ds => bit d + value ds


def Valid : Nat → List Nat → Prop
  | _, [] => True
  | k, d :: ds => k ≤ d ∧ Valid (d+1) ds

theorem bit_twice (d : Nat) : bit (d+1) + bit (d+1) = bit d := by
  rw [bit]
  grind

theorem bit_pos (d : Nat) : 0 < bit d := by
  induction d with
  | zero => rw [bit]; decide
  | succ d ih => have := bit_twice d; grind

theorem bit_mono {d e : Nat} (h : d ≤ e) : bit e ≤ bit d := by
  induction e with
  | zero => have : d = 0 := by omega
            subst d
            grind
  | succ e ih =>
    by_cases he : d = e+1
    · subst d; grind
    have := ih (by omega)
    have := bit_twice e
    have := bit_pos e
    grind

theorem value_nonneg (w : List Nat) : 0 ≤ value w := by
  induction w with
  | nil => rw [value]
  | cons d ds ih => rw [value]; have := bit_pos d; grind

theorem value_lt {k : Nat} {w : List Nat} (hw : Valid (k+1) w) :
    value w < bit k := by
  induction w generalizing k with
  | nil => rw [value]; exact bit_pos k
  | cons d ds ih =>
    rw [Valid] at hw
    have := ih hw.2
    have := bit_mono hw.1
    have := bit_twice k
    rw [value]
    grind



theorem first_interval {d : Nat} {ds : List Nat} (h : Valid (d+1) ds) :
    bit d ≤ value (d::ds) ∧ value (d::ds) < bit d + bit d := by
  rw [value]
  have := value_nonneg ds
  have := value_lt h
  grind

theorem head_forced {d e : Nat} {ds es : List Nat}
    (hd : Valid (d+1) ds) (he : Valid (e+1) es)
    (h : value (d::ds) ≤ value (e::es)) : e ≤ d := by
  by_cases h' : e ≤ d
  · exact h'
  have := bit_mono (d := d+1) (e := e) (by omega)
  have := bit_twice d
  have := first_interval hd
  have := first_interval he
  grind

theorem unique_word {k : Nat} {w v : List Nat} (hw : Valid k w)
    (hv : Valid k v) (h : value w = value v) : w = v := by
  induction w generalizing k v with
  | nil =>
    cases v with
    | nil => rfl
    | cons e es =>
      rw [value, value] at h
      have := bit_pos e
      have := value_nonneg es
      grind
  | cons d ds ih =>
    cases v with
    | nil =>
      rw [value, value] at h
      have := bit_pos d
      have := value_nonneg ds
      grind
    | cons e es =>
      rw [Valid] at hw hv
      have h₁ := head_forced hw.2 hv.2 (by rw [h])
      have h₂ := head_forced hv.2 hw.2 (by rw [h])
      have : e = d := by omega
      subst e
      simp only [value] at h
      exact congrArg (List.cons d) (ih hw.2 hv.2 (by grind))


def Limit (P : Rat → Prop) (a : Rat) : Prop :=
  ∀ t, t < a → ∃ b, P b ∧ t < b ∧ b < a

def Pred (P : Rat → Prop) (a b : Rat) : Prop :=
  P b ∧ b < a ∧ ∀ c, P c → c < a → c ≤ b

theorem pred_unique {P : Rat → Prop} {a b c : Rat}
    (h : Pred P a b) (g : Pred P a c) : b = c :=
  Rat.le_antisymm (g.2.2 b h.1 h.2.1) (h.2.2 c g.1 g.2.1)

theorem pred_not_limit {P : Rat → Prop} {a b : Rat} (h : Pred P a b) :
    ¬ Limit P a := by
  intro hl
  obtain ⟨c, hc, hbc, hca⟩ := hl b h.2.1
  have := h.2.2 c hc hca
  grind



def Run (P : Rat → Prop) : Rat → Nat → List Nat → Prop
  | _, _, [] => True
  | a, p, d :: ds =>
    ds = [] ∨ 0 < a ∧
      ((Limit P a ∧ P (a - bit (d-p)) ∧ Run P (a - bit (d-p)) p ds) ∨
       ∃ b, Pred P a b ∧ Run P b (p+1) ds)

def Accept (P : Rat → Prop) (a : Rat) (w : List Nat) : Prop :=
  Run P a 0 w

theorem zero_test {P : Rat → Prop} {w : List Nat} :
    Accept P 0 w ↔ w.length ≤ 1 := by
  cases w with
  | nil => simp [Accept, Run]
  | cons d ds =>
    have h : ¬ (0 : Rat) < 0 := by decide
    simp [Accept, Run]

theorem run_prefix {P : Rat → Prop} {a : Rat} {p : Nat} {u v : List Nat}
    (h : Run P a p (u ++ v)) : Run P a p u := by
  induction u generalizing a p with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [List.cons_append, Run] at h
    rw [Run]
    rcases h with h | ⟨ha, h⟩
    · exact Or.inl (List.append_eq_nil_iff.mp h).1
    right
    refine ⟨ha, ?_⟩
    rcases h with ⟨hl, hm, hr⟩ | ⟨b, hb, hr⟩
    · exact Or.inl ⟨hl, hm, ih hr⟩
    · exact Or.inr ⟨b, hb, ih hr⟩


theorem run_transport {P Q : Rat → Prop} {a : Rat} {p : Nat} {w : List Nat}
    (same : ∀ t, t < a → (P t ↔ Q t)) (h : Run P a p w) : Run Q a p w := by
  induction w generalizing a p with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [Run] at h ⊢
    rcases h with h | ⟨ha, h⟩
    · exact Or.inl h
    refine Or.inr ⟨ha, ?_⟩
    rcases h with ⟨hl, hm, hr⟩ | ⟨b, hb, hr⟩
    · have ht := bit_pos (d-p)
      left
      refine ⟨?_, (same _ (by grind)).mp hm, ih (fun t h => same t (by grind)) hr⟩
      intro t h
      obtain ⟨b, hP, htb, hba⟩ := hl t h
      exact ⟨b, (same b hba).mp hP, htb, hba⟩
    · have hba := hb.2.1
      right
      exact ⟨b, ⟨(same b hba).mp hb.1, hba,
        fun c hc hca => hb.2.2 c ((same c hca).mpr hc) hca⟩,
        ih (fun t h => same t (by grind)) hr⟩


def UnitAt (P : Rat → Prop) (n : Nat) (x : Rat) : Prop :=
  ∃ w, Valid 1 w ∧ Accept P n w ∧ x = (n : Rat) + 1 - value w

theorem unit_bounds {P : Rat → Prop} {n : Nat} {x : Rat} (h : UnitAt P n x) :
    (n : Rat) < x ∧ x ≤ (n : Rat) + 1 := by
  obtain ⟨w, hw, _, hx⟩ := h
  have h₁ := value_lt (k := 0) hw
  rw [bit] at h₁
  have := value_nonneg w
  grind

def Stage : Nat → Rat → Prop
  | 0, x => x = 0
  | n+1, x => Stage n x ∨ UnitAt (Stage n) n x

def Model (x : Rat) : Prop := ∃ n, Stage n x

theorem stage_bounds {n : Nat} {x : Rat} (h : Stage n x) :
    0 ≤ x ∧ x ≤ (n : Rat) := by
  induction n with
  | zero => rw [Stage] at h; grind
  | succ n ih =>
    rw [Stage] at h
    rcases h with h | h
    · have := ih h; grind
    · have := unit_bounds h
      have := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
      grind

theorem stage_mono {n m : Nat} {x : Rat} (h : n ≤ m) (hx : Stage n x) :
    Stage m x := by
  induction m with
  | zero => have : n = 0 := by omega
            subst n
            exact hx
  | succ m ih =>
    by_cases he : n = m+1
    · rw [← he]; exact hx
    rw [Stage]
    exact Or.inl (ih (by omega))

theorem stage_closed {m n : Nat} {x : Rat} (hx : Stage m x)
    (le : x ≤ (n : Rat)) : Stage n x := by
  induction m with
  | zero => exact stage_mono (Nat.zero_le n) hx
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact stage_mono h hx
    rw [Stage] at hx
    rcases hx with h' | h'
    · exact ih h'
    have := unit_bounds h'
    have := Rat.natCast_le_natCast.mpr (show n ≤ m by omega)
    grind


theorem stage_iff {n : Nat} {x : Rat} :
    Stage n x ↔ Model x ∧ x ≤ (n : Rat) := by
  constructor
  · intro h; exact ⟨⟨n,h⟩, (stage_bounds h).2⟩
  · rintro ⟨⟨m,h⟩, hle⟩; exact stage_closed h hle

theorem stage_test {n : Nat} {w : List Nat} :
    Accept (Stage n) n w ↔ Accept Model n w := by
  have same : ∀ t : Rat, t < n → (Stage n t ↔ Model t) := by
    intro t ht
    rw [stage_iff]
    exact ⟨And.left, fun h => ⟨h, Rat.le_of_lt ht⟩⟩
  exact ⟨run_transport same, run_transport (fun t ht => (same t ht).symm)⟩

theorem unit_iff {n : Nat} {x : Rat} :
    UnitAt Model n x ↔ Model x ∧ (n : Rat) < x ∧ x ≤ (n : Rat) + 1 := by
  constructor
  · intro h
    refine ⟨⟨n+1, ?_⟩, unit_bounds h⟩
    rw [Stage]
    obtain ⟨w,hw,ha,hx⟩ := h
    exact Or.inr ⟨w,hw,stage_test.mpr ha,hx⟩
  · rintro ⟨hm, hlt, hle⟩
    have h : Stage (n+1) x := stage_iff.mpr ⟨hm, by grind⟩
    rw [Stage] at h
    rcases h with h | ⟨w,hw,ha,hx⟩
    · have := stage_bounds h; grind
    exact ⟨w,hw,stage_test.mp ha,hx⟩



theorem integer_test (n : Nat) {w : List Nat} (hw : Valid 1 w) :
    Model ((n : Rat) + 1 - value w) ↔ Accept Model n w := by
  constructor
  · intro hm
    have h₁ := value_lt (k := 0) hw
    rw [bit] at h₁
    have := value_nonneg w
    obtain ⟨v, hv, ha, he⟩ := (unit_iff (n := n)).mpr ⟨hm, by grind⟩
    have : w = v := unique_word hw hv (by grind)
    subst v
    exact ha
  · intro ha
    exact (unit_iff.mp (show UnitAt Model n _ from ⟨w,hw,ha,rfl⟩)).1

theorem bit_formula (n : Nat) : bit n = 1 / (2:Rat)^n := by
  have h : bit n * (2:Rat)^n = 1 := by
    induction n with
    | zero => rw [bit]; grind
    | succ n ih =>
      rw [Rat.pow_succ, bit]
      grind
  rw [Rat.div_def, Rat.one_mul]
  exact (Rat.inv_eq_of_mul_eq_one ((Rat.mul_comm _ _).trans h)).symm


theorem fine_bit {ε : Rat} (h : 0 < ε) (k : Nat) :
    ∃ d, k ≤ d ∧ bit d < ε := by
  let d := (1/ε).floor.toNat + k
  refine ⟨d, by unfold d; omega, ?_⟩
  rw [bit_formula, Rat.div_lt_iff (Rat.pow_pos (by decide)), Rat.mul_comm,
    ← Rat.div_lt_iff h]
  have hn : (1/ε).floor < ((2^d : Nat) : Int) := by
    have : d < 2^d := Nat.lt_two_pow_self
    have : (1/ε).floor ≤ (d : Int) := by unfold d; omega
    omega
  simpa using Rat.floor_lt_iff.mp hn

theorem zero_model : Model 0 := ⟨0,rfl⟩

theorem integer_model (n : Nat) : Model n := by
  cases n with
  | zero => exact zero_model
  | succ n =>
    have hm := (integer_test n (w := []) True.intro).mpr True.intro
    rw [value, show (n:Rat)+1-0 = ((n+1 : Nat) : Rat) by grind] at hm
    exact hm

theorem one_bit_model (n d : Nat) :
    Model ((n : Rat) + 1 - bit d) := by
  cases d with
  | zero =>
    rw [bit]
    have h : (n : Rat) + 1 - 1 = n := by grind
    rw [h]
    exact integer_model n
  | succ d =>
    have hv : Valid 1 [d+1] := ⟨by omega, True.intro⟩
    have hm := (integer_test n hv).mpr (Or.inl rfl)
    simpa [value, Rat.add_zero] using hm

theorem integer_limit (n : Nat) : Limit Model ((n : Rat)+1) := by
  intro t ht
  obtain ⟨d, _, h⟩ := fine_bit (ε := (n : Rat) + 1 - t) (by grind) 1
  have := bit_pos d
  exact ⟨_, one_bit_model n d, by grind, by grind⟩

theorem first_unit {x : Rat} (hx : x < 1) :
    Model x ↔ ∃ d, x = 1 - bit d := by
  constructor
  · intro hm
    by_cases hz : x = 0
    · exact ⟨0, by rw [hz,bit]; grind⟩
    have hnn := (stage_bounds hm.choose_spec).1
    obtain ⟨w, _, hw, he⟩ := (unit_iff (n := 0)).mpr ⟨hm, by grind⟩
    have len := zero_test.mp hw
    cases w with
    | nil => rw [value] at he; grind
    | cons d ds =>
      have : ds = [] := by simpa using len
      subst ds
      exact ⟨d, by simp only [value] at he; grind⟩
  · rintro ⟨d,rfl⟩
    simpa [Rat.zero_add] using one_bit_model 0 d


theorem first_pred (j : Nat) : Pred Model (1 - bit (j+1)) (1 - bit j) := by
  have h := bit_twice j
  have hp := bit_pos (j+1)
  refine ⟨by simpa [Rat.zero_add] using one_bit_model 0 j, by grind, ?_⟩
  intro c hc hlt
  obtain ⟨d,hd⟩ := (first_unit (x := c) (by grind)).mp hc
  by_cases h' : d ≤ j
  · have := bit_mono h'; grind
  · have := bit_mono (show j+1 ≤ d by omega); grind

theorem run_pred {a b : Rat} (hp : Pred Model a b) (ha : 0 < a)
    (p d : Nat) (ds : List Nat) :
    Run Model a p (d::ds) ↔ Run Model b (p+1) ds := by
  rw [Run]
  constructor
  · rintro (rfl | ⟨_, (⟨hl, _⟩ | ⟨c, hc, hr⟩)⟩)
    · exact True.intro
    · exact False.elim (pred_not_limit hp hl)
    · rw [pred_unique hp hc]; exact hr
  · exact fun h => Or.inr ⟨ha, Or.inr ⟨b,hp,h⟩⟩

theorem run_limit {a : Rat} (hl : Limit Model a) (ha : 0 < a)
    (p d : Nat) (ds : List Nat) (hb : Model (a - bit (d-p))) :
    Run Model a p (d::ds) ↔ Run Model (a - bit (d-p)) p ds := by
  rw [Run]
  constructor
  · rintro (rfl | ⟨_, (⟨_,_,hr⟩ | ⟨b, hpred, _⟩)⟩)
    · exact True.intro
    · exact hr
    · exact False.elim (pred_not_limit hpred hl)
  · exact fun h => Or.inr ⟨ha, Or.inl ⟨hl,hb,h⟩⟩



theorem first_run (d p : Nat) (w : List Nat) :
    Run Model (1 - bit d) p w ↔ w.length ≤ d+1 := by
  induction d generalizing p w with
  | zero =>
    rw [bit, show (1:Rat)-1 = 0 by grind]
    cases w with
    | nil => simp [Run]
    | cons e es =>
      have h : ¬ (0:Rat) < 0 := by decide
      simp [Run]
  | succ d ih =>
    cases w with
    | nil => simp [Run]
    | cons e es =>
      have hp := first_pred d
      have hb := hp.2.1
      have hn := (stage_bounds hp.1.choose_spec).1
      rw [run_pred hp (by grind), ih, List.length_cons]
      omega



theorem second_unit {d : Nat} {ds : List Nat} (hv : Valid 1 (d::ds)) :
    Model (2 - value (d::ds)) ↔ ds.length ≤ d+1 := by
  have h := integer_test 1 hv
  have h₂ : ((1:Nat) : Rat) + 1 = 2 := by grind
  rw [h₂] at h
  rw [h, Accept]
  have hl : Limit Model 1 := by simpa [Rat.zero_add] using integer_limit 0
  have hb : Model (1 - bit (d-0)) := by simpa [Rat.zero_add] using one_bit_model 0 d
  change Run Model 1 0 (d::ds) ↔ _
  rw [run_limit hl (by decide) 0 d ds hb]
  exact first_run d 0 ds

theorem nine_eighths : Model (9 / 8) := by
  have h := second_unit (d := 1) (ds := [2,3]) (by simp [Valid])
  have he : (9:Rat) / 8 = 2 - value [1,2,3] := by simp only [value, bit]; grind
  rw [he]
  exact h.mpr (by decide)

theorem seventeen_sixteenths : ¬ Model (17 / 16) := by
  have h := second_unit (d := 1) (ds := [2,3,4]) (by simp [Valid])
  have he : (17:Rat) / 16 = 2 - value [1,2,3,4] := by simp only [value, bit]; grind
  rw [he,h]
  decide

end Pilot.Digit

-- 模块 Pilot.Minimum




namespace Pilot.Exchange

def Split (M : Rat → Prop) (r x y : Rat) : Prop :=
  M x ∧ M y ∧ x < y + 1 ∧ y < x + 1 ∧ 2*r = x+y+1

def Earlier (M : Rat → Prop) (r : Rat) : Prop :=
  ∀ {c d t : Rat}, M c → M d → c < d + 1 → d < c + 1 →
    2*t = c+d+1 → t < r → M t

structure Minimal (M : Rat → Prop) (r u v : Rat) : Prop where
  missing : ¬ M r
  pair : Split M r u v
  ordered : u ≤ v
  earlier : Earlier M r
  least : ∀ {x y}, Split M r x y → x ≤ y → u ≤ x


def OrderedSet (M : Rat → Prop) : Prop :=
  ∀ P : Rat → Prop, (∃ x, M x ∧ P x) →
    ∃ x, M x ∧ P x ∧ ∀ y, M y → P y → x ≤ y

variable {M : Rat → Prop} {r u v a b c β : Rat}

def HasMinSum (M : Rat → Prop) (P : Rat → Rat → Prop) : Prop :=
  ∃ x y, M x ∧ M y ∧ P x y ∧
    ∀ i j, M i → M j → P i j → x+y ≤ i+j




theorem minimumPair (wo : OrderedSet M) (P : Rat → Rat → Prop)
    (hex : ∃ x y, M x ∧ M y ∧ P x y) : HasMinSum M P := by
  let Bad (d : Rat) := ∃ (Q : Rat → Rat → Prop) (c : Rat),
    M c ∧ Q c d ∧ (∀ i j, M i → M j → Q i j → c ≤ i) ∧ ¬ HasMinSum M Q
  have chooseBad (Q : Rat → Rat → Prop) (ex : ∃ i j, M i ∧ M j ∧ Q i j)
      (f : ¬ HasMinSum M Q) :
      ∃ d, M d ∧ Bad d ∧ ∃ c, M c ∧ Q c d := by
    obtain ⟨i,j,mi,mj,qij⟩ := ex
    obtain ⟨c,mc,⟨d,md,qcd⟩,low⟩ :=
      wo (fun x => ∃ y, M y ∧ Q x y) ⟨i,mi,j,mj,qij⟩
    exact ⟨d,md,⟨Q,c,mc,qcd,fun x y mx my q => low x mx ⟨y,my,q⟩,f⟩,c,mc,qcd⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨j,mj,bj,_⟩ := chooseBad P hex fail
  obtain ⟨d,md,⟨Q,c,mc,qcd,first,nq⟩,low⟩ := wo Bad ⟨j,mj,bj⟩
  let R := fun i j => Q i j ∧ i+j < c+d
  by_cases ex : ∃ i j, M i ∧ M j ∧ R i j
  · have good : HasMinSum M R := by
      apply Classical.byContradiction
      intro nr
      obtain ⟨y,my,bad,x,mx,qxy,lt⟩ := chooseBad R ex nr
      have := low y my bad
      have := first x y mx my qxy
      grind only
    obtain ⟨x,y,mx,my,⟨qxy,lt⟩,best⟩ := good
    apply nq
    refine ⟨x,y,mx,my,qxy,?_⟩
    intro i j mi mj qij
    by_cases h : i+j < c+d
    · exact best i j mi mj ⟨qij,h⟩
    · grind only
  · apply nq
    refine ⟨c,d,mc,md,qcd,?_⟩
    intro i j mi mj qij
    exact Classical.byContradiction fun h => ex ⟨i,j,mi,mj,qij,Rat.not_le.mp h⟩



theorem chooseMinimal (wo : OrderedSet M)
    (bad : ∃ t x y, Split M t x y ∧ ¬ M t) :
    ∃ t x y, Minimal M t x y := by
  let P := fun x y => ∃ t, Split M t x y ∧ ¬ M t
  obtain ⟨t,x,y,hxy,nt⟩ := bad
  obtain ⟨a,b,ma,mb,⟨w,hw,nw⟩,best⟩ :=
    minimumPair wo P ⟨x,y,hxy.1,hxy.2.1,t,hxy,nt⟩
  have early : Earlier M w := by
    intro i j s mi mj ij ji eq lt
    apply Classical.byContradiction
    intro ns
    have := best i j mi mj ⟨s,⟨mi,mj,ij,ji,eq⟩,ns⟩
    have := hw.2.2.2.2
    grind only
  obtain ⟨u,mu,⟨v,uv⟩,minu⟩ :=
    wo (fun i => ∃ j, Split M w i j) ⟨a,ma,b,hw⟩
  have ord : u ≤ v := by
    obtain ⟨_,mv,lt,gt,eq⟩ := uv
    exact minu v mv ⟨u,mv,mu,gt,lt,by grind only⟩
  exact ⟨w,u,v,nw,uv,ord,early,fun {i j} h _ => minu i h.1 ⟨j,h⟩⟩


theorem noShift (H : Minimal M r u v)
    (left : Split M u c a) (right : Split M v β b)
    (ca : c ≤ a) (bb : β ≤ b) :
    ∀ h : Rat, 0 < h → h < 1 → M (a-h) → M (β+h) → β+h < u → False := by
  intro h hp hs ma mb lt
  obtain ⟨mc,_,_,ac,eu⟩ := left
  obtain ⟨_,mb',_,br,ev⟩ := right
  obtain ⟨_,_,_,vu,er⟩ := H.pair
  have uv := H.ordered
  have half : 2*(h/2) = h := by grind
  have ml : M (u-h/2) :=
    H.earlier mc ma (by grind only) (by grind only) (by grind only) (by grind only)
  have mr : M (v+h/2) :=
    H.earlier mb mb' (by grind only) (by grind only) (by grind only) (by grind only)
  have small := H.least (x := u-h/2) (y := v+h/2)
    ⟨ml,mr,by grind only,by grind only,by grind only⟩ (by grind only)
  grind only

end Pilot.Exchange

-- 模块 Pilot.Exchange






namespace Pilot.Exchange


def path (A : Rat → Rat) : Nat → Rat → Rat
  | 0, t => t
  | n+1, t => path A n (A t)





structure Blocks (M : Rat → Prop) (A cap : Rat → Rat)
    (Wall : Rat → Prop) : Prop where
  nonneg : ∀ {p}, M p → 0 ≤ p
  child : ∀ {p}, M p → M (A p)
  down : ∀ {p}, M p → A p ≤ p
  strict : ∀ {p}, M p → 0 < p → A p < p
  small : ∀ {p q}, M p → M q → p ≤ q → q < 1 → A p ≤ A q
  split : ∀ {p}, M p → 0 < p →
    ∃ c, M c ∧ c ≤ A p ∧ A p < c + 1 ∧ 2*p = c + A p + 1
  wall : ∀ {q}, M q → 1 ≤ q → Wall (cap q)
  capLow : ∀ {q}, M q → 1 ≤ q → 1 ≤ cap q
  capMono : ∀ {p q}, M p → M q → 1 ≤ p → p ≤ q → cap p ≤ cap q
  block : ∀ {q}, M q → 1 ≤ q → ∃ E : Rat,
    q < E ∧ 2*(E-q) = cap q - A q ∧
    (∀ w, Wall w → q < w → E ≤ w) ∧
    (∀ t, q ≤ t → t < E → A t = A q + 2*(t-q) ∧ (M t ↔ M (A t)))

structure Local (M : Rat → Prop) (A cap : Rat → Rat)
    (Wall : Rat → Prop) (r : Rat) : Prop extends Blocks M A cap Wall where
  earlier : Earlier M r

variable {M : Rat → Prop} {A cap : Rat → Rat} {Wall : Rat → Prop}
    {r p q u β : Rat}

private theorem below_one (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpq : p ≤ q) (h1 : q < 1) (n : Nat) : path A n p ≤ path A n q := by
  induction n generalizing p q with
  | zero => exact hpq
  | succ n ih =>
    have h := S.down hq
    exact ih (S.child hp) (S.child hq) (S.small hp hq hpq h1) (by grind only)

private theorem path_down (S : Local M A cap Wall r) (hp : M p)
    (n : Nat) : path A n p ≤ p ∧ 0 ≤ path A n p := by
  induction n generalizing p with
  | zero => exact ⟨Rat.le_refl, S.nonneg hp⟩
  | succ n ih =>
    have h := S.down hp
    obtain ⟨he, hf⟩ := ih (S.child hp)
    exact ⟨show path A n (A p) ≤ p by grind only, hf⟩

private theorem child_lt_cap (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpq : p ≤ q) (h1 : 1 ≤ q) : A p < cap q := by
  by_cases h : 1 ≤ p
  · obtain ⟨E, hE, he, _, _⟩ := S.block hp h
    have := S.capMono hp hq h hpq
    grind only
  · have := S.capLow hq h1
    have := S.down hp
    grind only





private def Move (M : Rat → Prop) (A : Rat → Rat) (Wall : Rat → Prop)
    (p q : Rat) : Prop :=
  ∃ h : Rat, 0 < h ∧ h < 1 ∧ M (p-h) ∧ M (q+h) ∧
    (q+h = p ∨ ∀ w, Wall w → q < w → q+h < w) ∧
    (∀ t, M t → q ≤ t → t ≤ q+h → A t ≠ p)

private theorem swap (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (h : q < p) (hgap : p < q+1) : Move M A Wall p q := by
  have ep : p-(p-q) = q := by grind only
  have eq : q+(p-q) = p := by grind only
  refine ⟨p-q, by grind only, by grind only, by rw [ep]; exact hq,
          by rw [eq]; exact hp, .inl eq, ?_⟩
  intro t ht hqt htp hAt
  have := S.down ht
  have := S.nonneg hq
  have := S.strict ht (by grind only)
  grind only

private theorem lift (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpr : p < r) (hpq : p ≤ q) (h1 : 1 ≤ q) (hpos : 0 < p)
    (mv : Move M A Wall (A p) (A q)) : Move M A Wall p q := by
  obtain ⟨d, hd, hd1, hl, hr, top, avoid⟩ := mv
  obtain ⟨E, hE, he, hw, affine⟩ := S.block hq h1
  have hcap : A q < cap q := by grind only
  have htop : A q + d < cap q := by
    cases top with
    | inl e => rw [e]; exact child_lt_cap S hp hq hpq h1
    | inr below => exact below _ (S.wall hq h1) hcap
  let h := d / 2
  have hh : 2*h = d := by unfold h; grind
  have hL : M (p-h) := by
    obtain ⟨c, hc, hca, hac, hsum⟩ := S.split hp hpos
    exact S.earlier hc hl (by grind only) (by grind only) (by grind only) (by grind only)
  have hend : q+h < E := by grind only
  have hR : M (q+h) := by
    obtain ⟨e, iff⟩ := affine _ (by grind only) hend
    apply iff.mpr
    rw [show A (q+h) = A q + d by grind only]
    exact hr
  refine ⟨h, by grind only, by grind only, hL, hR, .inr ?_, ?_⟩
  · intro w hwall hqw
    have := hw w hwall hqw
    grind only
  · intro t ht hqt htq eq
    have := (affine t hqt (by grind only)).1
    exact avoid (A t) (S.child ht) (by grind only) (by grind only) (by rw [eq])

private theorem crossing (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpr : p < r) (hgap : p < q+1) (n : Nat)
    (bad : path A n q < path A n p) : Move M A Wall p q := by
  induction n generalizing p q with
  | zero => exact swap S hp hq bad hgap
  | succ n ih =>
    by_cases hpq : p ≤ q
    · have h1 : 1 ≤ q := by
        by_cases hq1 : q < 1
        · have := below_one S hp hq hpq hq1 (n+1)
          grind only
        · grind only
      have hpos : 0 < p := by
        have := (path_down S hp (n+1)).1
        have := (path_down S hq (n+1)).2
        grind only
      obtain ⟨c, _, hc, _, he⟩ := S.split hq (by grind only)
      have := S.down hp
      exact lift S hp hq hpr hpq h1 hpos
        (ih (S.child hp) (S.child hq) (by grind only) (by grind only) bad)
    · exact swap S hp hq (by grind only) hgap


theorem comparison (S : Local M A cap Wall r) (hu : M u) (hb : M β)
    (hbu : β < u) (hur : u < r) (hub : u < β + 1)
    (forbid : ∀ h : Rat, 0 < h → h < 1 → M (A u - h) → M (β + h) → β + h < u → False)
    (n : Nat) : path A n (A u) ≤ path A n β := by
  by_cases good : path A n (A u) ≤ path A n β
  · exact good
  have := S.down hu
  obtain ⟨h, hh, hh1, hl, hr, _, avoid⟩ :=
    crossing S (S.child hu) hb (by grind only) (by grind only) n (Rat.not_le.mp good)
  have hlt : β+h < u := by
    by_cases hle : u ≤ β+h
    · exact False.elim (avoid u hu (by grind only) hle rfl)
    · grind only
  exact False.elim (forbid h hh hh1 hl hr hlt)

end Pilot.Exchange

-- 模块 Pilot.Interval




namespace Pilot.Exchange
open Pilot.Digit

def Isolated (M : Rat → Prop) (p : Rat) : Prop := M p ∧ ¬ Limit M p




structure Precision (M : Rat → Prop) (A : Rat → Rat) (e : Rat → Nat) : Prop where
  zero : e 0 = 0
  step : ∀ {p}, Isolated M p → 0 < p →
    Isolated M (A p) ∧ e p = e (A p) + 1 ∧ Pred M p (p - bit (e p))


def NextLimit (M : Rat → Prop) (z l : Rat) : Prop :=
  z < l ∧ M l ∧ Limit M l ∧ ∀ y, z < y → M y → Limit M y → l ≤ y

variable {M Wall : Rat → Prop} {A cap : Rat → Rat} {e : Rat → Nat}
  {r u v β b x z l p : Rat}

theorem path_length (B : Blocks M A cap Wall) (P : Precision M A e)
    (hp : Isolated M p) (n : Nat) : path A n p = 0 ↔ e p ≤ n := by
  induction n generalizing p with
  | zero =>
    change p = 0 ↔ e p ≤ 0
    constructor
    · intro h; rw [h,P.zero]
    · intro h
      by_cases he : p = 0
      · exact he
      · have := B.nonneg hp.1
        have := (P.step hp (by grind only)).2.1
        omega
  | succ n ih =>
    by_cases h : p = 0
    · have := B.nonneg (B.child hp.1)
      have := B.down hp.1
      have ha : A p = p := by grind only
      change path A n (A p) = 0 ↔ e p ≤ n+1
      rw [ha,ih hp,h,P.zero]
      omega
    · have := B.nonneg hp.1
      obtain ⟨iso,ee,_⟩ := P.step hp (by grind only)
      change path A n (A p) = 0 ↔ e p ≤ n+1
      rw [ih iso,ee]
      omega

theorem path_nonneg (B : Blocks M A cap Wall) (hp : M p) (n : Nat) :
    0 ≤ path A n p := by
  induction n generalizing p with
  | zero => exact B.nonneg hp
  | succ n ih => exact ih (B.child hp)




theorem intervalExchange
    (B : Blocks M A cap Wall) (P : Precision M A e)
    (H : Minimal M r u v) (iu : Isolated M u) (ib : Isolated M β)
    (bp : 0 < β) (right : Split M v β b) (bb : β ≤ b)
    (base : z+1 ≤ v) (upper : v < x+1) (cutoff : l < u)
    (nx : NextLimit M x l) (nz : NextLimit M z (β + bit (e β))) :
    β < u ∧ (∀ n, path A (n+1) u ≤ path A n β) ∧
      bit (e β) / 2 < bit (e u) := by
  have omegaPos := bit_pos (e β)
  have top := nz.2.2.2 l (by have := nx.1; grind only) nx.2.1 nx.2.2.1
  have bu : β < u := by grind only
  have up : 0 < u := by grind only
  have uv := H.ordered
  have ur : u < r := by have := H.pair.2.2.2.2; grind only
  have ub : u < β + 1 := by
    have := right.2.2.2.1
    have := right.2.2.2.2
    grind only
  obtain ⟨c,mc,ca,ac,eq⟩ := B.split iu.1 up
  have left : Split M u c (A u) := ⟨mc,B.child iu.1,by grind only,ac,eq⟩
  have forbid := noShift H left right ca bb
  have paths := comparison (A := A) (cap := cap) (Wall := Wall)
    (r := r) ⟨B,H.earlier⟩ iu.1 ib.1 bu ur ub forbid
  refine ⟨bu,paths,?_⟩
  obtain ⟨ia,ee,_⟩ := P.step iu up
  have bz := (path_length B P ib (e β)).mpr (by omega)
  have az : path A (e β) (A u) = 0 :=
    Rat.le_antisymm (by have := paths (e β); grind only) (path_nonneg B ia.1 _)
  have le := bit_mono ((path_length B P ia (e β)).mp az)
  have ne : bit (e (A u)) ≠ bit (e β) := by
    intro he
    have ap := B.nonneg ia.1
    have lt : 0 < A u := by
      by_cases h : A u = 0
      · rw [h,P.zero,bit] at he
        have := (P.step ib bp).2.1
        have hsmall := bit_mono (d := 1) (e := e β) (by omega)
        have hhalf : bit 1 < 1 := by
          have H1 := bit_twice 0
          rw [show bit 0 = 1 by rfl] at H1
          grind only
        grind only
      · grind only
    have pred := (P.step ia lt).2.2.1
    rw [he] at pred
    exact forbid _ omegaPos (by grind only) pred nz.2.1 (by grind only)
  rw [ee]
  have := bit_twice (e (A u))
  have : 2 * (bit (e β) / 2) = bit (e β) := by grind
  grind only

end Pilot.Exchange

-- 模块 Pilot.Order










namespace Pilot.Digit
open Pilot.Exchange

private theorem leastNat (Q : Nat → Prop) (ex : ∃ i, Q i) :
    ∃ i, Q i ∧ ∀ j, Q j → i ≤ j := by
  obtain ⟨i,hi⟩ := ex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ Q j
    · obtain ⟨j,lt,hj⟩ := h
      exact ih j lt hj
    exact ⟨i,hi,fun j hj => Nat.le_of_not_lt fun lt => h ⟨j,lt,hj⟩⟩



def WordMax (P : Rat → Prop) (a : Rat) : Prop :=
  ∀ (p k : Nat) (Q : List Nat → Prop), (∃ w, Q w) →
    (∀ w, Q w → Valid k w ∧ Run P a p w) →
    ∃ w, Q w ∧ ∀ v, Q v → value v ≤ value w

variable {P : Rat → Prop} {a : Rat}



private theorem lowerState {d p : Nat} {ds : List Nat}
    (hne : ds ≠ []) (h : Run P a p (d :: ds)) :
    ∃ b q, P b ∧ b < a ∧ ∀ v, Run P a p (d :: v) → Run P b q v := by
  rw [Run] at h
  rcases h with h | ⟨_, (⟨hl, hb, _⟩ | ⟨b, hb, _⟩)⟩
  · contradiction
  · have := bit_pos (d-p)
    refine ⟨_, p, hb, by grind only, ?_⟩
    intro v hv
    rw [Run] at hv
    rcases hv with rfl | ⟨_, (⟨_, _, hv⟩ | ⟨_, pred, _⟩)⟩
    · exact True.intro
    · exact hv
    · exact False.elim (pred_not_limit pred hl)
  · refine ⟨b, p+1, hb.1, hb.2.1, ?_⟩
    intro v hv
    rw [Run] at hv
    rcases hv with rfl | ⟨_, (⟨hl, _, _⟩ | ⟨c, hc, hv⟩)⟩
    · exact True.intro
    · exact False.elim (pred_not_limit hb hl)
    · rw [pred_unique hb hc]
      exact hv

theorem wordMax (wo : OrderedSet P) (ha : P a) : WordMax P a := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,_,bad,low⟩ := wo (fun x => ¬ WordMax P x) ⟨a,ha,fail⟩
  have ih : ∀ b, P b → b < x → WordMax P b := by
    intro b hb lt
    apply Classical.byContradiction
    intro f
    have := low b hb f
    grind only
  apply bad
  intro p k Q ne ok
  by_cases has : ∃ d ds, Q (d :: ds)
  · obtain ⟨d,existsTail,least⟩ := leastNat (fun d => ∃ ds, Q (d :: ds)) has
    have tails : ∃ ds, Q (d :: ds) ∧ ∀ vs, Q (d :: vs) → value vs ≤ value ds := by
      by_cases cont : ∃ ds, Q (d :: ds) ∧ ds ≠ []
      · obtain ⟨ds,hds,hne⟩ := cont
        obtain ⟨b,q,hb,lt,run⟩ := lowerState hne (ok _ hds).2
        apply ih b hb lt q (d+1) (fun vs => Q (d :: vs)) existsTail
        intro vs hvs
        obtain ⟨hval,hacc⟩ := ok _ hvs
        rw [Valid] at hval
        exact ⟨hval.2,run vs hacc⟩
      · obtain ⟨ds,hds⟩ := existsTail
        refine ⟨ds,hds,?_⟩
        intro vs hvs
        have empty : vs = [] := Classical.byContradiction fun f => cont ⟨vs,hvs,f⟩
        rw [empty,value]
        exact value_nonneg ds
    obtain ⟨ds,hds,best⟩ := tails
    refine ⟨d::ds,hds,?_⟩
    intro v hv
    cases v with
    | nil => rw [value]; exact value_nonneg _
    | cons e es =>
      have le := least e ⟨es,hv⟩
      by_cases eq : d = e
      · subst e
        have := best es hv
        simp only [value]
        grind only
      · have hd := (ok _ hds).1
        have he := (ok _ hv).1
        rw [Valid] at hd he
        apply Classical.byContradiction
        intro f
        have := head_forced hd.2 he.2 (Rat.le_of_lt (Rat.not_le.mp f))
        omega
  · obtain ⟨w,hw⟩ := ne
    refine ⟨w,hw,?_⟩
    intro v hv
    cases v with
    | nil => rw [value]; exact value_nonneg _
    | cons e es => exact False.elim (has ⟨e,es,hv⟩)

theorem unitOrdered (wo : OrderedSet P) {n : Nat} (hn : P n) :
    OrderedSet (UnitAt P n) := by
  rintro Q ⟨x,⟨w,hw,ha,rfl⟩,hx⟩
  let R := fun v => Valid 1 v ∧ Run P n 0 v ∧ Q ((n:Rat) + 1 - value v)
  obtain ⟨z,⟨hz,haz,hq⟩,best⟩ :=
    wordMax wo hn 0 1 R ⟨w,hw,ha,hx⟩ (fun _ h => ⟨h.1,h.2.1⟩)
  refine ⟨_,⟨z,hz,haz,rfl⟩,hq,?_⟩
  rintro y ⟨v,hv,av,rfl⟩ hy
  have := best v ⟨hv,av,hy⟩
  grind only

theorem stageOrdered (n : Nat) : OrderedSet (Stage n) := by
  induction n with
  | zero =>
    rintro Q ⟨x,hx,hq⟩
    refine ⟨x,hx,hq,?_⟩
    intro y hy _
    rw [Stage] at hx hy
    grind only
  | succ n ih =>
    intro Q ex
    by_cases prior : ∃ x, Stage n x ∧ Q x
    · obtain ⟨x,hx,hq,best⟩ := ih Q prior
      refine ⟨x,stage_mono (by omega) hx,hq,?_⟩
      intro y hy hqy
      rw [Stage] at hy
      rcases hy with hy | hy
      · exact best y hy hqy
      · have := (stage_bounds hx).2
        have := (unit_bounds hy).1
        grind only
    · have now : ∀ y, Stage (n+1) y → Q y → UnitAt (Stage n) n y := by
        intro y hy hqy
        rw [Stage] at hy
        exact hy.resolve_left fun h => prior ⟨y,h,hqy⟩
      have hn : Stage n n := stage_iff.mpr ⟨integer_model n,Rat.le_refl⟩
      obtain ⟨y,hy,hqy⟩ := ex
      obtain ⟨x,hx,hq,best⟩ := unitOrdered ih hn Q ⟨y,now y hy hqy,hqy⟩
      exact ⟨x,by rw [Stage]; exact Or.inr hx,hq,fun t ht h => best t (now t ht h) h⟩



theorem modelOrdered : OrderedSet Model := by
  rintro Q ⟨y,⟨n,hy⟩,hQ⟩
  obtain ⟨x,hx,hq,best⟩ := stageOrdered n Q ⟨y,hy,hQ⟩
  refine ⟨x,⟨n,hx⟩,hq,?_⟩
  intro z hz h
  by_cases le : z ≤ (n : Rat)
  · exact best z (stage_iff.mpr ⟨hz,le⟩) h
  · have := (stage_bounds hx).2
    grind only



theorem modelMinimal (bad : ∃ t x y, Split Model t x y ∧ ¬ Model t) :
    ∃ t x y, Minimal Model t x y :=
  chooseMinimal modelOrdered bad

end Pilot.Digit

-- 模块 Pilot.Bridge


namespace Pilot
open Digit Exchange



inductive Fusible : Rat → Prop where
  | zero : Fusible 0
  | fuse (a b : Rat) : Fusible a → Fusible b → a < b+1 → b < a+1 →
      Fusible ((a+b+1)/2)

def ClosedUnderFusion (M : Rat → Prop) : Prop :=
  ∀ {t x y}, Split M t x y → M t



theorem model_fusible
    (split : ∀ t, Model t → 0 < t → ∃ c d, Split Model t c d)
    {x : Rat} (hx : Model x) : Fusible x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,mt,nt,low⟩ := modelOrdered (fun t => ¬ Fusible t) ⟨x,hx,bad⟩
  have tp : 0 < t := by
    have := (stage_bounds mt.choose_spec).1
    have ne : t ≠ 0 := fun h => nt (h.symm ▸ Fusible.zero)
    grind only
  obtain ⟨c,d,mc,md,cd,dc,eq⟩ := split t mt tp
  have smaller : ∀ a, Model a → a < t → Fusible a := by
    intro a ma lt
    apply Classical.byContradiction
    intro na
    have := low a ma na
    grind only
  apply nt
  have ht : t = (c+d+1)/2 := by
    have : 2*((c+d+1)/2) = c+d+1 := by grind
    grind only
  rw [ht]
  exact .fuse c d (smaller c mc (by grind only)) (smaller d md (by grind only)) cd dc

theorem equality_iff_closure
    (split : ∀ t, Model t → 0 < t → ∃ c d, Split Model t c d) :
    (∀ t, Model t ↔ Fusible t) ↔ ClosedUnderFusion Model := by
  constructor
  · rintro iff t a b ⟨ma,mb,ab,ba,eq⟩
    apply (iff t).mpr
    have ht : t = (a+b+1)/2 := by
      have : 2*((a+b+1)/2) = a+b+1 := by grind
      grind only
    rw [ht]
    exact .fuse a b ((iff a).mp ma) ((iff b).mp mb) ab ba
  · intro close t
    refine ⟨model_fusible split,?_⟩
    intro ht
    induction ht with
    | zero => exact zero_model
    | fuse a b _ _ ab ba ma mb =>
      exact close (x := a) (y := b) ⟨ma,mb,ab,ba,by grind⟩



theorem missing_isolated {M : Rat → Prop} {r u v : Rat}
    (closed : ∀ {x}, Limit M x → M x)
    (missing : ¬ M r) (early : Earlier M r) (pair : Split M r u v) :
    Isolated M u := by
  obtain ⟨mu,mv,uv,vu,eq⟩ := pair
  refine ⟨mu,?_⟩
  intro lim
  apply missing
  apply closed
  intro t lt
  have get : ∃ w, M w ∧ v-1 < w ∧ 2*t-v-1 < w ∧ w < u := by
    by_cases h : v-1 ≤ 2*t-v-1
    · obtain ⟨w,mw,h₁,h₂⟩ := lim (2*t-v-1) (by grind only)
      exact ⟨w,mw,by grind only⟩
    · obtain ⟨w,mw,h₁,h₂⟩ := lim (v-1) (by grind only)
      exact ⟨w,mw,by grind only⟩
  obtain ⟨w,mw,lo,hi,wu⟩ := get
  let s := (w+v+1)/2
  have hs : 2*s = w+v+1 := by unfold s; grind
  exact ⟨s,early mw mv (by grind only) (by grind only) hs (by grind only),
    by grind only,by grind only⟩

end Pilot

-- 模块 Pilot.WellOrder




namespace Pilot
open Exchange

private def Good (x : Rat) : Prop :=
  Fusible x ∧ OrderedSet (fun y => Fusible y ∧ y ≤ x)

private theorem goodOrdered : OrderedSet Good := by
  rintro P ⟨x,gx,px⟩
  obtain ⟨y,⟨fy,yx⟩,⟨gy,py⟩,low⟩ :=
    gx.2 (fun t => Good t ∧ P t) ⟨x,⟨gx.1,Rat.le_refl⟩,gx,px⟩
  refine ⟨y,gy,py,?_⟩
  intro z gz pz
  by_cases h : z ≤ x
  · exact low z ⟨gz.1,h⟩ ⟨gz,pz⟩
  · grind only

private theorem extend_good {x : Rat} (fx : Fusible x)
    (prev : ∀ y, Fusible y → y < x → Good y) : Good x := by
  refine ⟨fx,?_⟩
  rintro P ⟨a,⟨fa,ax⟩,pa⟩
  by_cases ex : ∃ z, Good z ∧ z < x ∧ P z
  · obtain ⟨z,gz,⟨zx,pz⟩,low⟩ := goodOrdered (fun z => z < x ∧ P z) ex
    refine ⟨z,⟨gz.1,by grind only⟩,pz,?_⟩
    rintro y ⟨fy,_⟩ py
    by_cases h : y < x
    · exact low y (prev y fy h) ⟨h,py⟩
    · grind only
  · refine ⟨a,⟨fa,ax⟩,pa,?_⟩
    rintro y ⟨fy,_⟩ py
    by_cases h : y < x
    · exact False.elim (ex ⟨y,prev y fy h,h,py⟩)
    · grind only

theorem fusible_nonneg {x : Rat} (fx : Fusible x) : 0 ≤ x := by
  induction fx with
  | zero => exact Rat.le_refl
  | fuse => grind

private theorem bad_below {x : Rat} (fx : Fusible x) (bad : ¬ Good x) :
    ∃ a b, Good a ∧ Good b ∧ (∃ t, Split Good t a b ∧ ¬ Good t) ∧ a+b+1 ≤ 2*x := by
  induction fx with
  | zero =>
    exact False.elim (bad (extend_good .zero fun y fy lt => by
      have := fusible_nonneg fy; grind only))
  | fuse a b fa fb ab ba ia ib =>
    by_cases ga : Good a
    · by_cases gb : Good b
      · exact ⟨a,b,ga,gb,⟨_,⟨ga,gb,ab,ba,by grind⟩,bad⟩,by grind⟩
      · obtain ⟨u,v,gu,gv,e,le⟩ := ib gb
        exact ⟨u,v,gu,gv,e,by grind⟩
    · obtain ⟨u,v,gu,gv,e,le⟩ := ia ga
      exact ⟨u,v,gu,gv,e,by grind⟩

private theorem fusible_good {x : Rat} (fx : Fusible x) : Good x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,ga,gb,e,_⟩ := bad_below fx bad
  obtain ⟨u,v,gu,gv,⟨t,⟨_,_,uv,vu,eq⟩,ng⟩,low⟩ :=
    minimumPair goodOrdered (fun i j => ∃ t, Split Good t i j ∧ ¬ Good t)
      ⟨a,b,ga,gb,e⟩
  have ft : Fusible t := by
    rw [show t = (u+v+1)/2 by grind]
    exact .fuse u v gu.1 gv.1 uv vu
  apply ng
  apply extend_good ft
  intro y fy lt
  apply Classical.byContradiction
  intro ny
  obtain ⟨i,j,gi,gj,h,le⟩ := bad_below fy ny
  have := low i j gi gj h
  grind only

theorem fusibleOrdered : OrderedSet Fusible := by
  rintro P ⟨x,fx,px⟩
  obtain ⟨y,gy,py,low⟩ := goodOrdered P ⟨x,fusible_good fx,px⟩
  exact ⟨y,gy.1,py,fun z fz pz => low z (fusible_good fz) pz⟩

end Pilot

-- 模块 Pilot.Floor








namespace Pilot.Digit

private theorem lastNat (Q : Nat → Prop) (ne : ∃ i, Q i) (n : Nat)
    (bound : ∀ i, Q i → i ≤ n) : ∃ i, Q i ∧ ∀ j, Q j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := ne
    exact ⟨i,hi,fun j hj => Nat.le_trans (bound j hj) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hn : Q (n+1)
    · exact ⟨_, hn, bound⟩
    apply ih
    intro i hi
    have := bound i hi
    have : i ≠ n+1 := fun eq => hn (eq ▸ hi)
    omega

private theorem tailState {x : Rat} {d p : Nat} {ds : List Nat}
    (hne : ds ≠ []) (hr : Run Model x p (d::ds)) :
    ∃ b q, Model b ∧ b < x ∧
      ∀ v, Run Model x p (d::v) ↔ Run Model b q v := by
  rw [Run] at hr
  rcases hr with h | ⟨hx, (⟨hl,hm,_⟩ | ⟨b,hb,_⟩)⟩
  · contradiction
  · have := bit_pos (d-p)
    exact ⟨_,p,hm,by grind only,fun v => run_limit hl hx p d v hm⟩
  · exact ⟨_,p+1,hb.1,hb.2.1,run_pred hb hx p d⟩

def Eligible (x : Rat) (p k : Nat) (t : Rat) (w : List Nat) : Prop :=
  Valid k w ∧ Run Model x p w ∧ t ≤ value w

def WordCeiling (x : Rat) : Prop :=
  ∀ (p k : Nat) (t : Rat), (∃ w, Eligible x p k t w) →
    ∃ w, Eligible x p k t w ∧ ∀ v, Eligible x p k t v → value w ≤ value v

private theorem bestHead {x t : Rat} {p k : Nat} (ht : 0 < t)
    (ne : ∃ w, Eligible x p k t w) :
    ∃ d, (∃ ds, Eligible x p k t (d::ds)) ∧
      ∀ e es, Eligible x p k t (e::es) → e ≤ d := by
  obtain ⟨m,_,lt⟩ := fine_bit ht 0
  let Q := fun d => ∃ ds, Eligible x p k t (d::ds)
  have ex : ∃ d, Q d := by
    obtain ⟨w,hw⟩ := ne
    cases w with
    | nil => have := hw.2.2; rw [value] at this; grind only
    | cons d ds => exact ⟨d,ds,hw⟩
  have bound : ∀ d, Q d → d ≤ m := by
    rintro d ⟨ds,hv,_,hle⟩
    rw [Valid] at hv
    by_cases le : d ≤ m
    · exact le
    have := bit_mono (d := m+1) (e := d) (by omega)
    have := bit_twice m
    have := first_interval hv.2
    grind only
  obtain ⟨d,hd,best⟩ := lastNat Q ex m bound
  exact ⟨d,hd,fun e es h => best e ⟨es,h⟩⟩

private theorem bestTail {x t : Rat} {p k d : Nat}
    (ih : ∀ b, Model b → b < x → WordCeiling b)
    (ne : ∃ ds, Eligible x p k t (d::ds)) :
    ∃ ds, Eligible x p k t (d::ds) ∧
      ∀ vs, Eligible x p k t (d::vs) → value ds ≤ value vs := by
  obtain ⟨ds,hv,hr,ht⟩ := ne
  rw [Valid] at hv
  rw [value] at ht
  by_cases empty : ds = []
  · subst ds
    exact ⟨[],⟨hv,hr,ht⟩,fun vs _ => value_nonneg vs⟩
  obtain ⟨b,q,hb,lt,step⟩ := tailState empty hr
  obtain ⟨ws,⟨hw,rw',tw⟩,best⟩ :=
    ih b hb lt q (d+1) (t-bit d) ⟨ds,hv.2,(step ds).mp hr,by grind only⟩
  refine ⟨ws,⟨⟨hv.1, hw⟩,(step ws).mpr rw',by rw [value]; grind only⟩,?_⟩
  rintro vs ⟨vv,rv,tv⟩
  rw [Valid] at vv
  rw [value] at tv
  exact best vs ⟨vv.2,(step vs).mp rv,by grind only⟩

theorem wordCeiling {a : Rat} (ha : Model a) : WordCeiling a := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,_,bad,low⟩ := modelOrdered (fun x => ¬ WordCeiling x) ⟨a,ha,fail⟩
  have ih : ∀ b, Model b → b < x → WordCeiling b := by
    intro b hb lt
    apply Classical.byContradiction
    intro f
    have := low b hb f
    grind only
  apply bad
  intro p k t ne
  by_cases ht : 0 < t
  · obtain ⟨d,ex,top⟩ := bestHead ht ne
    obtain ⟨ds,hd,best⟩ := bestTail ih ex
    refine ⟨d::ds,hd,?_⟩
    intro v hv
    cases v with
    | nil => have := hv.2.2; rw [value] at this; grind only
    | cons e es =>
      have le := top e es hv
      by_cases eq : d = e
      · subst e
        have := best es hv
        simp only [value]
        grind only
      · have h1 := hd.1
        have h2 := hv.1
        rw [Valid] at h1 h2
        apply Classical.byContradiction
        intro f
        have := head_forced h2.2 h1.2 (Rat.le_of_lt (Rat.not_le.mp f))
        omega
  · exact ⟨[],⟨True.intro,True.intro,by rw [value]; grind only⟩,
      fun v _ => value_nonneg v⟩



theorem modelFloor {x : Rat} (hx : 0 ≤ x) :
    ∃ y, Model y ∧ y ≤ x ∧ ∀ z, Model z → z ≤ x → z ≤ y := by
  let n := x.floor.toNat
  have hn : (n : Int) = x.floor := by
    have : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
    exact Int.toNat_of_nonneg this
  have left : (n : Rat) ≤ x := by simpa [← hn, Rat.intCast_natCast] using Rat.floor_le x
  have right : x ≤ (n : Rat) + 1 := by
    apply Rat.le_of_lt
    simpa [← hn, Rat.intCast_natCast] using Rat.lt_floor_add_one x
  let t := (n : Rat) + 1 - x
  have candidates : ∀ z, Model z → z ≤ x → (n : Rat) < z →
      ∃ w, Eligible n 0 1 t w ∧ z = (n : Rat) + 1 - value w := by
    intro z mz zx nz
    obtain ⟨w,hv,hr,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,nz,Rat.le_trans zx right⟩
    exact ⟨w,⟨hv,hr,by unfold t; grind only⟩,eq⟩
  by_cases ne : ∃ w, Eligible n 0 1 t w
  · obtain ⟨w,⟨hv,hr,ht⟩,best⟩ := wordCeiling (integer_model n) 0 1 t ne
    have hw := (integer_test n hv).mpr hr
    have bound := value_lt (k := 0) hv
    rw [bit] at bound
    refine ⟨_,hw,by unfold t at ht; grind only,?_⟩
    intro z mz zx
    by_cases nz : (n : Rat) < z
    · obtain ⟨v,ev,eq⟩ := candidates z mz zx nz
      have := best v ev
      grind only
    · grind only
  · refine ⟨n,integer_model n,left,?_⟩
    intro z mz zx
    apply Classical.byContradiction
    intro f
    obtain ⟨w,hw,_⟩ := candidates z mz zx (Rat.not_le.mp f)
    exact ne ⟨w,hw⟩



theorem modelClosed {x : Rat} (h : Limit Model x) : Model x := by
  obtain ⟨b,⟨n,hb⟩,_,lt⟩ := h (x-1) (by grind only)
  have := (stage_bounds hb).1
  obtain ⟨y,hy,le,best⟩ := modelFloor (x := x) (by grind only)
  by_cases eq : y = x
  · exact eq ▸ hy
  obtain ⟨z,hz,yz,zx⟩ := h y (by grind only)
  have := best z hz (Rat.le_of_lt zx)
  grind only

end Pilot.Digit

-- 模块 Pilot.Live


namespace Pilot.Digit



theorem replace_tail {P : Rat → Prop} {a : Rat} {p d : Nat} {w v : List Nat}
    (h : Run P a p (w ++ d :: v)) (j : Nat) : Run P a p (w ++ [j]) := by
  induction w generalizing a p with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    rw [List.cons_append,Run] at h ⊢
    rcases h with h | ⟨ha, (⟨hl,hm,hr⟩ | ⟨b,hb,hr⟩)⟩
    · simp at h
    · exact Or.inr ⟨ha,Or.inl ⟨hl,hm,ih hr⟩⟩
    · exact Or.inr ⟨ha,Or.inr ⟨b,hb,ih hr⟩⟩

theorem valid_finer {w v : List Nat} {k d j : Nat}
    (h : Valid k (w ++ d :: v)) (le : d ≤ j) :
    Valid k w ∧ Valid k (w ++ [j]) := by
  induction w generalizing k with
  | nil =>
    change Valid k (d :: v) at h
    rw [Valid] at h
    exact ⟨True.intro,Nat.le_trans h.1 le,True.intro⟩
  | cons e es ih =>
    rw [List.cons_append,Valid] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    exact ⟨⟨h.1,h₁⟩,h.1,h₂⟩

theorem value_append (w v : List Nat) :
    value (w ++ v) = value w + value v := by
  induction w with
  | nil => simp [value]
  | cons e es ih => rw [List.cons_append,value,ih,value,Rat.add_assoc]



theorem prefix_limit {n d : Nat} {w v : List Nat}
    (hw : Valid 1 (w ++ d :: v)) (ha : Accept Model n (w ++ d :: v)) :
    Model ((n : Rat) + 1 - value w) ∧ Limit Model ((n : Rat) + 1 - value w) := by
  refine ⟨(integer_test n (valid_finer hw (Nat.le_refl d)).1).mpr (run_prefix ha),?_⟩
  intro t ht
  obtain ⟨j,le,small⟩ := fine_bit (ε := (n : Rat) + 1 - value w - t) (by grind) d
  have h := (integer_test n (valid_finer hw le).2).mpr (replace_tail ha j)
  rw [value_append,value,value] at h
  have := bit_pos j
  exact ⟨_,h,by grind only,by grind only⟩

end Pilot.Digit

-- 模块 Pilot.Translate










namespace Pilot.Digit




theorem read_from_prefix {n : Nat} {u w : List Nat}
    (hw : Valid 1 (u ++ w)) (ha : Accept Model n (u ++ w)) (v : List Nat) :
    Accept Model ((n : Rat) + 1 - value u) (w ++ v) ↔
    Accept Model ((n : Rat) + 1 - value (u ++ w)) v := by
  induction w generalizing u with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨_,hl⟩ := prefix_limit hw ha
    have hu := (valid_finer hw (Nat.le_refl d)).1
    have bound := value_lt (k := 0) hu
    rw [bit] at bound
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have pos : 0 < (n : Rat) + 1 - value u := by grind only
    have hw' : Valid 1 ((u ++ [d]) ++ ds) := by simpa using hw
    have ha' : Accept Model n ((u ++ [d]) ++ ds) := by simpa using ha
    have hd := (integer_test n (valid_finer hw (Nat.le_refl d)).2).mpr
      (replace_tail ha d)
    have eq : (n : Rat) + 1 - value (u ++ [d]) =
        (n : Rat) + 1 - value u - bit (d-0) := by
      rw [value_append, value, value]
      grind only
    rw [eq] at hd
    have step := ih hw' ha'
    rw [eq, List.append_assoc, List.singleton_append] at step
    rw [List.cons_append]
    exact (run_limit hl pos 0 d (ds ++ v) hd).trans step

theorem read_from_next_integer {n : Nat} {w : List Nat}
    (hw : Valid 1 w) (ha : Accept Model n w) (v : List Nat) :
    Accept Model ((n+1 : Nat) : Rat) (w ++ v) ↔
    Accept Model ((n : Rat) + 1 - value w) v := by
  have h := read_from_prefix (n := n) (u := []) (w := w) hw ha v
  rw [List.nil_append, value, show (n : Rat) + 1 - 0 = ((n+1 : Nat) : Rat)
      by grind] at h
  exact h



theorem translate_test {n : Nat} {w v : List Nat} {a : Rat}
    (hw : Valid 1 w) (ha : Accept Model n w)
    (eq : a = (n : Rat) + 1 - value w) (hv : Valid 1 (w ++ v)) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  have h := (integer_test (n+1) hv).trans (read_from_next_integer hw ha v)
  rw [← eq, value_append, show ((n+1 : Nat) : Rat) + 1 - (value w + value v) =
      a + 1 - value v by grind] at h
  exact h


theorem model_add_one {a : Rat} (ha : Model a) : Model (a + 1) := by
  obtain ⟨n,h⟩ := ha
  induction n with
  | zero =>
    rw [Stage] at h
    rw [h, Rat.zero_add]
    exact integer_model 1
  | succ n ih =>
    rw [Stage] at h
    rcases h with h | ⟨w,hw,ha,eq⟩
    · exact ih h
    have test := translate_test (v := []) hw (stage_test.mp ha) eq (by simpa using hw)
    rw [value, show a + 1 - 0 = a + 1 by grind only] at test
    exact test.mpr True.intro


theorem last_cases (w : List Nat) :
    w = [] ∨ ∃ u d, w = u ++ [d] := by
  cases h : w.reverse with
  | nil => left; simpa using congrArg List.reverse h
  | cons d ds =>
    right
    exact ⟨ds.reverse,d,by simpa using congrArg List.reverse h⟩

theorem valid_last {k d : Nat} {u v : List Nat}
    (h : Valid k (u ++ d :: v)) : k ≤ d ∧ Valid (d+1) v := by
  induction u generalizing k with
  | nil => exact h
  | cons c cs ih =>
    rw [List.cons_append, Valid] at h
    obtain ⟨hle,hv⟩ := ih h.2
    exact ⟨by have := h.1; omega,hv⟩

theorem valid_extend {k d : Nat} {u v : List Nat}
    (h : Valid k (u ++ [d])) (hv : Valid (d+1) v) :
    Valid k (u ++ d :: v) := by
  induction u generalizing k with
  | nil => exact ⟨(valid_last h).1,hv⟩
  | cons c cs ih =>
    rw [List.cons_append, Valid] at h
    exact ⟨h.1, ih h.2⟩




theorem lower_boundary {n d : Nat} {u : List Nat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d])) :
    Model ((n : Rat) + 1 - value (u ++ [d]) - bit d) := by
  induction d generalizing u with
  | zero => have := (valid_last hw).1; omega
  | succ d ih =>
    have eq : (n : Rat) + 1 - value (u ++ [d+1]) - bit (d+1) =
        (n : Rat) + 1 - value u - bit d := by
      rw [value_append, value, value]
      have := bit_twice d
      grind only
    rw [eq]
    rcases last_cases u with rfl | ⟨t,j,rfl⟩
    · rw [value, show (n : Rat) + 1 - 0 = (n : Rat) + 1 by grind only]
      exact one_bit_model n d
    have hw' := (valid_finer hw (Nat.le_refl _)).1
    have ha' : Accept Model n (t ++ [j]) := run_prefix ha
    rw [List.append_assoc, List.singleton_append] at hw
    have hj := (valid_last hw).2
    rw [Valid] at hj
    by_cases he : j = d
    · subst j
      exact ih hw' ha'
    have hv : Valid 1 ((t ++ [j]) ++ [d]) := by
      rw [List.append_assoc, List.singleton_append]
      exact valid_extend hw' ⟨by omega,True.intro⟩
    have h := (integer_test n hv).mpr (replace_tail ha d)
    have hs : (n : Rat) + 1 - value ((t ++ [j]) ++ [d]) =
        (n : Rat) + 1 - value (t ++ [j]) - bit d := by
      rw [value_append, value, value]; grind only
    rwa [hs] at h

theorem tail_choices {v : List Nat} {d : Nat}
    (h : value v ≤ bit d) : Valid 0 v → v = [d] ∨ Valid (d+1) v := by
  intro hv
  cases v with
  | nil => exact Or.inr True.intro
  | cons c cs =>
    rw [Valid] at hv
    by_cases hc : d+1 ≤ c
    · exact Or.inr ⟨hc,hv.2⟩
    have := bit_mono (show c ≤ d by omega)
    have hn := value_nonneg cs
    rw [value] at h
    have h0 : value cs = 0 := by grind only
    have eq := unique_word (w := c::cs) (k := 0) ⟨hv.1,hv.2⟩
      (v := [d]) ⟨Nat.zero_le d, True.intro⟩ (by rw [value,value,value]; grind only)
    exact Or.inl eq



theorem last_bit_test {n d : Nat} {u v : List Nat} {a : Rat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d]))
    (eq : a = (n : Rat) + 1 - value (u ++ [d]))
    (hv : Valid 0 v) (le : value v ≤ bit d) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  rcases tail_choices le hv with rfl | finer
  · have h := model_add_one (lower_boundary hw ha)
    rw [← eq, show a - bit d + 1 = a + 1 - value [d] by
      rw [value,value]; grind only] at h
    exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
  · apply translate_test hw ha eq
    rw [List.append_assoc, List.singleton_append]
    exact valid_extend hw finer


def OnMesh (x : Rat) (d : Nat) : Prop := ∃ k : Int, x = (k : Rat) * bit d

theorem OnMesh.integer (z : Int) (d : Nat) : OnMesh z d := by
  induction d with
  | zero => exact ⟨z,by rw [bit]; grind only⟩
  | succ d ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+k,?_⟩
    rw [Rat.intCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]
    exact h

theorem OnMesh.finer {x : Rat} {c d : Nat} (hx : OnMesh x c)
    (h : c ≤ d) : OnMesh x d := by
  induction d with
  | zero => have : c = 0 := by omega
            exact this ▸ hx
  | succ d ih =>
    by_cases he : c = d+1
    · exact he ▸ hx
    obtain ⟨k,hk⟩ := ih (by omega)
    refine ⟨k+k,?_⟩
    rw [Rat.intCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]
    exact hk

theorem OnMesh.add {x y : Rat} {d : Nat} (hx : OnMesh x d) (hy : OnMesh y d) :
    OnMesh (x+y) d := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,by rw [Rat.intCast_add,Rat.add_mul,hi,hj]⟩

theorem OnMesh.sub {x y : Rat} {d : Nat} (hx : OnMesh x d) (hy : OnMesh y d) :
    OnMesh (x-y) d := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i-j,by rw [Rat.intCast_sub,hi,hj]; grind⟩

theorem OnMesh.bit_self (d : Nat) : OnMesh (bit d) d :=
  ⟨1,by rw [Rat.intCast_one,Rat.one_mul]⟩

theorem OnMesh.minimal {x : Rat} {d : Nat} (hx : OnMesh x d) (pos : 0 < x) :
    bit d ≤ x := by
  obtain ⟨k,rfl⟩ := hx
  have hk : (0:Int) < k := by
    rw [← Rat.intCast_lt_intCast, ← Rat.mul_lt_mul_right (bit_pos d)]
    simpa [Rat.zero_mul] using pos
  apply Classical.byContradiction
  intro h
  have lt : (k : Rat) < 1 := by
    rw [← Rat.mul_lt_mul_right (bit_pos d), Rat.one_mul]
    exact Rat.not_le.mp h
  have : k < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using lt)
  omega

theorem stem_mesh {k d : Nat} {u : List Nat}
    (h : Valid k (u ++ [d+1])) : OnMesh (value u) d := by
  induction u generalizing k with
  | nil => rw [value]; exact OnMesh.integer 0 d
  | cons e es ih =>
    rw [List.cons_append,Valid] at h
    have := (valid_last h.2).1
    exact ((OnMesh.bit_self e).finer (by omega : e ≤ d)).add (ih h.2)

theorem last_index {n d e : Nat} {u : List Nat}
    (h : Valid 1 (u ++ [d]))
    (hm : OnMesh ((n : Rat) + 1 - value (u ++ [d])) e) : d ≤ e := by
  cases d with
  | zero => omega
  | succ d =>
    by_cases he : d+1 ≤ e
    · exact he
    have hi : OnMesh ((n : Rat) + 1) d := by
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
    have hd := (hi.sub (stem_mesh h)).sub (hm.finer (show e ≤ d by omega))
    rw [show (n : Rat) + 1 - value u - ((n : Rat) + 1 - value (u ++ [d+1])) =
        bit (d+1) by rw [value_append,value,value]; grind only] at hd
    have := hd.minimal (bit_pos _)
    have := bit_twice d
    have := bit_pos (d+1)
    grind only




theorem model_test {a : Rat} {e : Nat} {v : List Nat}
    (ha : Model a) (hm : OnMesh a e) (hv : Valid 0 v) (le : value v ≤ bit e) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  have ints (n : Nat) : Model ((n : Rat) + 1 - value v) ↔ Accept Model n v := by
    rcases tail_choices (Rat.le_trans le (bit_mono (Nat.zero_le e))) hv with rfl | hf
    · rw [show (n : Rat) + 1 - value [0] = (n : Rat) by rw [value,value,bit]; grind only]
      exact ⟨fun _ => Or.inl rfl,fun _ => integer_model n⟩
    · exact integer_test n hf
  obtain ⟨n,hs⟩ := ha
  induction n with
  | zero =>
    rw [Stage] at hs
    rw [hs]
    exact ints 0
  | succ n ih =>
    rw [Stage] at hs
    rcases hs with h | ⟨w,hw,hr,eq⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value,show (n : Rat) + 1 - 0 = ((n+1 : Nat) : Rat) by grind] at eq
      rw [eq]
      exact ints (n+1)
    · rw [eq] at hm
      exact last_bit_test hw (stage_test.mp hr) eq hv
        (Rat.le_trans le (bit_mono (last_index hw hm)))



theorem mesh_iff {n d e : Nat} {u : List Nat} (h : Valid 1 (u ++ [d])) :
    OnMesh ((n : Rat) + 1 - value (u ++ [d])) e ↔ d ≤ e := by
  refine ⟨last_index h, ?_⟩
  intro le
  cases d with
  | zero => have := (valid_last h).1; omega
  | succ d =>
    have hi : OnMesh ((n : Rat) + 1) d := by
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
    rw [value_append,value,value,Rat.add_zero]
    exact (hi.finer (by omega)).sub
      (((stem_mesh h).finer (by omega)).add ((OnMesh.bit_self _).finer le))



private theorem expansion_aux {D : Rat} {d k : Nat} (h : OnMesh D d)
    (lo : 0 ≤ D) (hi : D < bit k + bit k) :
    ∃ v, Valid k v ∧ value v = D := by
  by_cases stop : d < k
  · have := bit_mono (show d+1 ≤ k by omega)
    have := bit_twice d
    have hn : ¬ 0 < D := by
      intro pos
      have := h.minimal pos
      grind only
    exact ⟨[],True.intro,by rw [value]; grind only⟩
  by_cases small : D < bit k
  · obtain ⟨v,hv,eq⟩ := expansion_aux (k := k+1) h lo (by rw [bit_twice]; exact small)
    refine ⟨v,?_,eq⟩
    cases v with
    | nil => exact True.intro
    | cons c cs => exact ⟨Nat.le_trans (Nat.le_succ _) hv.1,hv.2⟩
  · have hr := h.sub ((OnMesh.bit_self k).finer (by omega))
    obtain ⟨v,hv,eq⟩ := expansion_aux (k := k+1) hr (by grind only)
      (by rw [bit_twice]; grind only)
    exact ⟨k::v,⟨Nat.le_refl _,hv⟩,by rw [value,eq]; grind only⟩
termination_by d + 1 - k
decreasing_by all_goals omega

def Dyadic (x : Rat) : Prop := ∃ d, OnMesh x d

theorem expansion {D : Rat} (hd : Dyadic D) (lo : 0 ≤ D) (hi : D ≤ 1) :
    ∃ v, Valid 0 v ∧ value v = D := by
  obtain ⟨d,h⟩ := hd
  exact expansion_aux h lo (by rw [bit]; grind only)



def AcceptValue (a D : Rat) : Prop :=
  ∃ v, Valid 0 v ∧ value v = D ∧ Accept Model a v




theorem arbitrary_test {a D : Rat} (ha : Model a) (hd : Dyadic D)
    (lo : 0 ≤ D) (bound : ∃ e, OnMesh a e ∧ D ≤ bit e) :
    Model (a + 1 - D) ↔ AcceptValue a D := by
  obtain ⟨e,hm,le⟩ := bound
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := expansion hd lo (Rat.le_trans le (bit_mono (Nat.zero_le e)))
    subst D
    exact ⟨v,hv,rfl,(model_test ha hm hv le).mp h⟩
  · rintro ⟨v,hv,rfl,hr⟩
    exact (model_test ha hm hv le).mpr hr

end Pilot.Digit

-- 模块 Pilot.Carry










namespace Pilot.Digit

variable {P : Rat → Prop} {a : Rat} {p k e d : Nat}

private theorem carryHead (le : k+1 ≤ e) :
    bit e + bit e = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = bit e + bit e := by
  cases e with
  | zero => omega
  | succ i =>
    rw [bit_twice]
    by_cases eq : i = k
    · exact Or.inl (by rw [eq])
    exact Or.inr ⟨[i],⟨by omega,True.intro⟩,Or.inl rfl,by rw [value,value,Rat.add_zero]⟩



private theorem restoreHead {b : Rat} {q : Nat} {t : Rat}
    (le : k+1 ≤ e)
    (restore : ∀ v, Run P b q v → Run P a p (e :: v))
    (ih : t = bit e ∨ ∃ v, Valid (e+1) v ∧ Run P b q v ∧ value v = t) :
    bit e + t = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = bit e + t := by
  rcases ih with eq | ⟨v,hv,hr,hval⟩
  · rw [eq]
    exact carryHead le
  · exact Or.inr ⟨e :: v,⟨le,hv⟩,restore _ hr,by rw [value,hval]⟩



theorem carryWord {w : List Nat}
    (hv : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d])) :
    value (w ++ [d]) + bit d = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = value (w ++ [d]) + bit d := by
  induction w generalizing k a p with
  | nil =>
    rw [List.nil_append,Valid] at hv
    rw [List.nil_append,value,value,Rat.add_zero]
    exact carryHead hv.1
  | cons e es ih =>
    rw [List.cons_append,Valid] at hv
    rw [List.cons_append,Run] at hr
    rw [List.cons_append,value,Rat.add_assoc]
    rcases hr with h | ⟨ha,(⟨hl,hm,ht⟩ | ⟨b,hb,ht⟩)⟩
    · simp at h
    · exact restoreHead hv.1
        (fun _ h => Or.inr ⟨ha,Or.inl ⟨hl,hm,h⟩⟩) (ih hv.2 ht)
    · exact restoreHead hv.1
        (fun _ h => Or.inr ⟨ha,Or.inr ⟨b,hb,h⟩⟩) (ih hv.2 ht)



theorem predecessorCandidate {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d])) :
    Model ((n : Rat) + 1 - value (w ++ [d]) - bit d) := by
  rcases carryWord (k := 0) hv ha with eq | ⟨v,hv',hr,eq⟩
  · rw [bit] at eq
    rw [show (n : Rat) + 1 - value (w ++ [d]) - bit d = n by grind only]
    exact integer_model n
  · rw [show (n : Rat) + 1 - value (w ++ [d]) - bit d =
        (n : Rat) + 1 - value v by grind only]
    exact (integer_test n hv').mpr hr


theorem carryBound {w : List Nat}
    (hv : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d])) :
    value (w ++ [d]) + bit d ≤ bit k := by
  rcases carryWord hv hr with eq | ⟨v,hv',_,eq⟩
  · rw [eq]
  · rw [← eq]; exact Rat.le_of_lt (value_lt hv')

private theorem readHead {v : List Nat}
    (hv : Valid k v) (lo : bit e ≤ value v) (hi : value v < bit e + bit e) :
    ∃ vs, v = e :: vs ∧ Valid (e+1) vs := by
  cases v with
  | nil =>
    rw [value] at lo
    have := bit_pos e
    grind only
  | cons f fs =>
    rw [Valid] at hv
    have hf := first_interval hv.2
    by_cases eq : e = f
    · subst f; exact ⟨fs,rfl,hv.2⟩
    by_cases h : e < f
    · have := bit_mono (d := e+1) (e := f) (by omega)
      have := bit_twice e
      grind only
    · have := bit_mono (d := f+1) (e := e) (by omega)
      have := bit_twice f
      grind only



theorem interiorExtension {w v : List Nat}
    (hw : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d]))
    (hv : Valid (k+1) v)
    (lo : value (w ++ [d]) < value v)
    (hi : value v < value (w ++ [d]) + bit d) :
    ∃ j js, v = (w ++ [d]) ++ j :: js := by
  induction w generalizing k a p v with
  | nil =>
    simp only [List.nil_append,value,Rat.add_zero] at lo hi
    obtain ⟨vs,rfl,_⟩ := readHead hv (Rat.le_of_lt lo) hi
    cases vs with
    | nil => rw [value,value] at lo; grind only
    | cons j js => exact ⟨j,js,rfl⟩
  | cons e es ih =>
    rw [List.cons_append,Valid] at hw
    rw [List.cons_append,Run] at hr
    rw [List.cons_append,value] at lo hi
    have bound : value (es ++ [d]) + bit d ≤ bit e := by
      rcases hr with h | ⟨_,(⟨_,_,ht⟩ | ⟨_,_,ht⟩)⟩
      · simp at h
      · exact carryBound hw.2 ht
      · exact carryBound hw.2 ht
    have := value_nonneg (es ++ [d])
    obtain ⟨vs,rfl,hvs⟩ := readHead (e := e) hv (by grind only) (by grind only)
    rw [value] at lo hi
    have sub : ∃ j js, vs = (es ++ [d]) ++ j :: js := by
      rcases hr with h | ⟨_,(⟨_,_,ht⟩ | ⟨_,_,ht⟩)⟩
      · simp at h
      · exact ih hw.2 ht hvs (by grind only) (by grind only)
      · exact ih hw.2 ht hvs (by grind only) (by grind only)
    obtain ⟨j,js,rfl⟩ := sub
    exact ⟨j,js,rfl⟩




theorem isolatedPredecessor {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d]))
    (isol : ¬ Limit Model ((n : Rat) + 1 - value (w ++ [d]))) :
    Pred Model ((n : Rat) + 1 - value (w ++ [d]))
      ((n : Rat) + 1 - value (w ++ [d]) - bit d) := by
  have := bit_pos d
  refine ⟨predecessorCandidate hv ha, by grind only, ?_⟩
  intro z mz lt
  apply Classical.byContradiction
  intro h
  have bound := carryBound (k := 0) hv ha
  rw [bit] at bound
  have := value_nonneg (w ++ [d])
  obtain ⟨v,hv',hr,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨j,js,rfl⟩ := interiorExtension (k := 0) hv ha hv'
    (by grind only) (by grind only)
  exact isol (prefix_limit hv' hr).2



theorem limitSubtraction {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d]))
    (lim : Limit Model ((n : Rat) + 1 - value (w ++ [d])))
    {j : Nat} (le : d ≤ j) :
    Model ((n : Rat) + 1 - value (w ++ [d]) - bit j) := by
  by_cases eq : d = j
  · subst j; exact predecessorCandidate hv ha
  obtain ⟨z,mz,gt,lt⟩ := lim _ (show (n : Rat) + 1 - value (w ++ [d]) - bit d <
      (n : Rat) + 1 - value (w ++ [d]) from by have := bit_pos d; grind only)
  have bound := carryBound (k := 0) hv ha
  rw [bit] at bound
  have := value_nonneg (w ++ [d])
  obtain ⟨v,hv',hr,he⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨i,is,rfl⟩ := interiorExtension (k := 0) hv ha hv'
    (by grind only) (by grind only)
  have fine : Valid 1 ((w ++ [d]) ++ [j]) := by
    have extend : ∀ (k : Nat) (s : List Nat), Valid k (s ++ [d]) →
        Valid k ((s ++ [d]) ++ [j]) := by
      intro k s
      induction s generalizing k with
      | nil =>
        intro h
        exact ⟨h.1,by omega,True.intro⟩
      | cons e es ih =>
        intro h
        exact ⟨h.1,ih _ h.2⟩
    exact extend _ w hv
  have hm := (integer_test n fine).mpr (replace_tail hr j)
  rw [value_append,value,value,Rat.add_zero] at hm
  rw [show (n : Rat) + 1 - value (w ++ [d]) - bit j =
      (n : Rat) + 1 - (value (w ++ [d]) + bit j) by grind only]
  exact hm

private theorem splitLast (xs : List Nat) : xs = [] ∨ ∃ w d, xs = w ++ [d] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl | ⟨w,d,rfl⟩
    · exact Or.inr ⟨[],x,rfl⟩
    · exact Or.inr ⟨x::w,d,rfl⟩



theorem isolatedStep {x : Rat} (hx : Model x) (pos : 0 < x)
    (isol : ¬ Limit Model x) :
    ∃ d : Nat, 0 < d ∧ Pred Model x (x - bit d) := by
  obtain ⟨m,hm⟩ := hx
  induction m with
  | zero =>
    rw [Stage] at hm
    grind only
  | succ n ih =>
    rw [Stage] at hm
    rcases hm with h | ⟨xs,hv,ha,eq⟩
    · exact ih h
    have ha' := stage_test.mp ha
    rcases splitLast xs with rfl | ⟨w,j,rfl⟩
    · rw [value] at eq
      have eq : x = (n:Rat) + 1 := by grind only
      exact False.elim (isol (eq.symm ▸ integer_limit n))
    · have last : ∀ (w : List Nat) k, Valid k (w ++ [j]) → k ≤ j := by
        intro w
        induction w with
        | nil => exact fun _ h => h.1
        | cons i is hi =>
          intro k h
          have h1 : k ≤ i := h.1
          have h2 := hi (i+1) h.2
          omega
      refine ⟨j,last w 1 hv,?_⟩
      rw [eq]
      exact isolatedPredecessor hv ha' (eq ▸ isol)

end Pilot.Digit


-- 模块 Pilot.Transition
namespace Pilot.Digit



theorem destinations {a : Rat} {e : Nat} (ma : Model a) (ha : 0 < a)
    (mesh : OnMesh a (e+1)) :
    (Limit Model a ∧ Model (a-bit (e+1))) ∨
    ∃ b, Pred Model a b ∧ OnMesh b e := by
  obtain ⟨n,ms⟩ := ma
  induction n with
  | zero => rw [Stage] at ms; grind only
  | succ n ih =>
    rw [Stage] at ms
    rcases ms with h | ⟨w,hw,hr,eq⟩
    · exact ih h
    have test := stage_test.mp hr
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value] at eq
      rw [show a = (n:Rat)+1 by grind only]
      exact .inl ⟨integer_limit n,one_bit_model n (e+1)⟩
    rw [eq] at mesh ⊢
    have bound := last_index hw mesh
    by_cases h : Limit Model ((n:Rat)+1-value (u++[d]))
    · exact .inl ⟨h,limitSubtraction hw test h bound⟩
    · right
      refine ⟨_, isolatedPredecessor hw test h, ?_⟩
      cases d with
      | zero => have := (valid_last hw).1; omega
      | succ d =>
        have hi : OnMesh ((n:Rat)+1) d := by
          simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
        have m := ((hi.sub (stem_mesh hw)).sub (OnMesh.bit_self d)).finer
          (show d ≤ e by omega)
        rw [show (n:Rat)+1-value (u++[d+1])-bit (d+1) =
            (n:Rat)+1-value u-bit d by
          have := bit_twice d
          rw [value_append,value,value]
          grind only]
        exact m





theorem safeStep {a : Rat} {k p d : Nat} (ma : Model a) (ha : 0 < a)
    (pk : p ≤ k) (kd : k < d) (mesh : OnMesh a (k-p)) :
    ∃ b q, Model b ∧ b < a ∧ q ≤ d ∧ OnMesh b (d-q) ∧
      ((Limit Model a ∧ b = a-bit (d-p) ∧ q = p) ∨
        (Pred Model a b ∧ q = p+1)) ∧
      ∀ ds, Run Model a p (d::ds) ↔ Run Model b q ds := by
  have eq : d-p = (d-(p+1))+1 := by omega
  have align := mesh.finer (show k-p ≤ (d-(p+1))+1 by omega)
  rcases destinations ma ha align with ⟨lim,sub⟩ | ⟨b,pred,bm⟩
  · rw [← eq] at sub align
    have := bit_pos (d-p)
    exact ⟨_,p,sub,by grind only,by omega,align.sub (OnMesh.bit_self _),
      .inl ⟨lim,rfl,rfl⟩,fun ds => run_limit lim ha p d ds sub⟩
  · exact ⟨b,p+1,pred.1,pred.2.1,by omega,bm,.inr ⟨pred,rfl⟩,run_pred pred ha p d⟩

end Pilot.Digit

-- 模块 Pilot.Successor


namespace Pilot.Digit
open Pilot.Exchange

def Succ (x y : Rat) : Prop := Model y ∧ Pred Model y x

variable {x y z : Rat}

theorem nonneg (h : Model x) : 0 ≤ x := (stage_bounds h.choose_spec).1

theorem Succ.le (h : Succ x y) (mz : Model z) (lt : x < z) : y ≤ z := by
  by_cases a : z < y
  · have := h.2.2.2 z mz a
    grind only
  · grind only

theorem Succ.unique (h : Succ x y) (g : Succ x z) : y = z :=
  Rat.le_antisymm (h.le g.1 g.2.2.1) (g.le h.1 h.2.2.1)

theorem succ_exists (mx : Model x) : ∃ y, Succ x y := by
  obtain ⟨y,my,lt,best⟩ :=
    modelOrdered (fun z => x < z) ⟨_,model_add_one mx,by grind only⟩
  refine ⟨y,my,mx,lt,?_⟩
  intro z mz zy
  by_cases h : x < z
  · have := best z mz h
    grind only
  · grind only


theorem isolatedWord (mx : Model x) (pos : 0 < x) (iso : ¬ Limit Model x) :
    ∃ (n : Nat) (u : List Nat) (d : Nat),
      Valid 1 (u ++ [d+1]) ∧ Accept Model n (u ++ [d+1]) ∧
      x = (n:Rat) + 1 - value (u ++ [d+1]) := by
  obtain ⟨n,hn⟩ := mx
  induction n with
  | zero => rw [Stage] at hn; grind only
  | succ n ih =>
    rw [Stage] at hn
    rcases hn with h | ⟨w,hw,ha,eq⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value] at eq
      have h : x = (n:Rat)+1 := by grind only
      exact False.elim (iso (h.symm ▸ integer_limit n))
    cases d with
    | zero => have := (valid_last hw).1; omega
    | succ d => exact ⟨n,u,d,hw,stage_test.mp ha,eq⟩



private theorem change_penultimate {a : Rat} {p k d e j : Nat} {u v : List Nat}
    (ma : Model a) (pk : p ≤ k) (mesh : OnMesh a (k-p))
    (hv : Valid (k+1) (u ++ [d]))
    (run : Run Model a p (u ++ e :: j :: v)) :
    Run Model a p (u ++ [d,d+1]) := by
  induction u generalizing a p k with
  | nil =>
    rw [List.nil_append,Run] at run
    have pos := (run.resolve_left (by simp)).1
    obtain ⟨b,q,_,_,_,_,_,step⟩ := safeStep ma pos pk (d := d) hv.1 mesh
    exact (step [d+1]).mpr (Or.inl rfl)
  | cons i is ih =>
    rw [List.cons_append] at run ⊢
    have pos : 0 < a := by
      rw [Run] at run
      exact (run.resolve_left (by simp)).1
    obtain ⟨b,q,mb,_,qi,bm,_,step⟩ := safeStep ma pos pk (d := i) hv.1 mesh
    exact (step _).mpr (ih mb qi bm hv.2 ((step _).mp run))



theorem sibling {n d e : Nat} {u : List Nat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d]))
    (iso : ¬ Limit Model ((n:Rat)+1-value (u ++ [d]))) (de : d ≤ e) :
    Succ ((n:Rat)+1-value (u ++ [e])-bit e) ((n:Rat)+1-value (u ++ [e])) := by
  have hv := (valid_finer hw de).2
  have hr : Accept Model n (u ++ [e]) := replace_tail ha e
  have := bit_pos e
  refine ⟨(integer_test n hv).mpr hr, predecessorCandidate hv hr,by grind only,?_⟩
  intro z mz lt
  apply Classical.byContradiction
  intro h
  have bound := carryBound (k := 0) hv hr
  rw [bit] at bound
  have := value_nonneg (u ++ [e])
  obtain ⟨v,vv,rv,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨j,js,rfl⟩ := interiorExtension (k := 0) hv hr vv (by grind only) (by grind only)
  rw [List.append_assoc,List.singleton_append] at rv
  have m0 : OnMesh (n:Rat) (0-0) := by
    simpa [Rat.intCast_natCast] using OnMesh.integer (n:Int) 0
  have ext := change_penultimate (k := 0) (p := 0) (integer_model n)
    (Nat.le_refl _) m0 hw rv
  have val : Valid 1 ((u ++ [d]) ++ [d+1]) := by
    rw [List.append_assoc,List.singleton_append]
    exact valid_extend hw ⟨Nat.le_refl _,True.intro⟩
  apply iso
  apply (prefix_limit val ?_).2
  rw [List.append_assoc,List.singleton_append]
  exact ext




def Gap (x : Rat) (k : Nat) : Prop :=
  Succ x (x + bit (k+1)) ∧ OnMesh x k

theorem Succ.gap (s : Succ x y) : ∃ k, Gap x k ∧ y = x + bit (k+1) := by
  have pos : 0 < y := by have := nonneg s.2.1; have := s.2.2.1; grind only
  have iso := pred_not_limit s.2
  obtain ⟨n,u,k,hw,ha,eq⟩ := isolatedWord s.1 pos iso
  have low := pred_unique s.2 (by rw [eq] at iso ⊢; exact isolatedPredecessor hw ha iso :
    Pred Model y (y - bit (k+1)))
  have hi : OnMesh ((n:Rat)+1) k := by
    simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) k
  have al := (hi.sub (stem_mesh hw)).sub (OnMesh.bit_self k)
  have e : y = x + bit (k+1) := by grind only
  refine ⟨k,⟨e ▸ s,?_⟩,e⟩
  rw [value_append,value,value] at eq
  have := bit_twice k
  rw [show x = (n:Rat)+1-value u-bit k by grind only]
  exact al

theorem gap_exists (mx : Model x) : ∃ k, Gap x k := by
  obtain ⟨y,s⟩ := succ_exists mx
  obtain ⟨k,g,_⟩ := s.gap
  exact ⟨k,g⟩

theorem bit_lt {i j : Nat} (h : i < j) : bit j < bit i := by
  have := bit_mono (d := i+1) (e := j) h
  have := bit_twice i
  have := bit_pos (i+1)
  grind only

theorem bit_inj {i j : Nat} (eq : bit i = bit j) : i = j := by
  by_cases a : i < j
  · have := bit_lt a; grind only
  by_cases b : j < i
  · have := bit_lt b; grind only
  omega

variable {k : Nat}

theorem Gap.unique {j : Nat} (g : Gap x k) (h : Gap x j) : k = j := by
  have := g.1.unique h.1
  have := bit_inj (i := k+1) (j := j+1) (by grind only)
  omega

theorem Gap.halve (g : Gap x k) : Gap (x + bit (k+1)) (k+1) := by
  let y := x + bit (k+1)
  have s : Succ x y := g.1
  have iso := pred_not_limit s.2
  have pos : 0 < y := by have := nonneg s.2.1; have := s.2.2.1; grind only
  obtain ⟨n,u,d,hw,ha,eq⟩ := isolatedWord s.1 pos iso
  have low := pred_unique s.2 (by rw [eq] at iso ⊢; exact isolatedPredecessor hw ha iso :
    Pred Model y (y - bit (d+1)))
  have h : bit (d+1) = bit (k+1) := by unfold y at low; grind only
  have hd := bit_inj h
  have : d = k := by omega
  subst d
  rw [eq] at iso
  have step := sibling (e := k+2) hw ha iso (by omega)
  have half := bit_twice (k+1)
  rw [value_append,value,value] at eq step
  have ts : (n:Rat)+1-(value u+(bit (k+2)+0)) = y+bit (k+2) := by grind only
  rw [ts,show y+bit (k+2)-bit (k+2)=y by grind only] at step
  exact ⟨step,(g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self _)⟩


theorem Succ.halve (s : Succ x y) (t : Succ y z) : 2*(z-y) = y-x := by
  obtain ⟨k,g,rfl⟩ := s.gap
  have := t.unique g.halve.1
  have := bit_twice (k+1)
  grind only


def chain (x : Rat) (k j : Nat) := x + bit k - bit (k+j)

theorem chain_zero : chain x k 0 = x := by unfold chain; grind only

theorem chain_add (x : Rat) (k j : Nat) :
    chain x k (j+1) = chain x k j + bit (k+j+1) := by
  unfold chain
  rw [← Nat.add_assoc]
  have := bit_twice (k+j)
  grind only

theorem Gap.chain_gap (g : Gap x k) (j : Nat) : Gap (chain x k j) (k+j) := by
  induction j with
  | zero => rw [chain_zero]; exact g
  | succ j ih => rw [chain_add,← Nat.add_assoc]; exact ih.halve

theorem Gap.chain_succ (g : Gap x k) (j : Nat) :
    Succ (chain x k j) (chain x k (j+1)) := by
  rw [chain_add]
  exact (g.chain_gap j).1

theorem Gap.cofinal (g : Gap x k) {t : Rat} (h : t < x+bit k) :
    ∃ j, t < chain x k j ∧ chain x k j < x+bit k ∧ Model (chain x k j) := by
  obtain ⟨d,_,lt⟩ := fine_bit (ε := x+bit k-t) (by grind only) k
  have := bit_mono (show d ≤ k+d by omega)
  have := bit_pos (k+d)
  exact ⟨d,by unfold chain; grind only,by unfold chain; grind only,
    (g.chain_succ d).2.1⟩


theorem Gap.nextLimit (g : Gap x k) : NextLimit Model x (x+bit k) := by
  have lim : Limit Model (x+bit k) := by
    intro t h
    obtain ⟨j,lt,up,m⟩ := g.cofinal h
    exact ⟨_,m,lt,up⟩
  refine ⟨by have := bit_pos k; grind only, modelClosed lim,lim,?_⟩
  intro t xt _ ht
  by_cases lt : t < x+bit k
  · obtain ⟨j,gt,_⟩ := g.cofinal lt
    have before : ∀ i, chain x k i < t := by
      intro i
      induction i with
      | zero => rw [chain_zero]; exact xt
      | succ i ih =>
        obtain ⟨b,mb,bi,bt⟩ := ht _ ih
        have := (g.chain_succ i).le mb bi
        grind only
    have := before j
    grind only
  · grind only

theorem Gap.exhaust (g : Gap x k) (my : Model y) (lo : x ≤ y)
    (hi : y < x+bit k) : ∃ i, y = chain x k i := by
  obtain ⟨j,gt,_⟩ := g.cofinal hi
  apply Classical.byContradiction
  intro no
  have before : ∀ i, chain x k i < y := by
    intro i
    have ne : y ≠ chain x k i := fun e => no ⟨i,e⟩
    induction i with
    | zero => rw [chain_zero] at ne ⊢; grind only
    | succ i ih =>
      have ne' : y ≠ chain x k i := fun e => no ⟨i,e⟩
      have := (g.chain_succ i).le my (ih ne')
      grind only
  have := before j
  grind only



theorem chain_formula (x : Rat) (k : Nat) (j : Nat) :
    chain x k (j+1) = x + 2*bit (k+1) - bit (k+1) / (2:Rat)^j := by
  have e : bit (k+(j+1)) = bit (k+1) / (2:Rat)^j := by
    induction j with
    | zero => rw [Rat.pow_zero]; grind
    | succ j ih =>
      rw [← Nat.add_assoc k (j+1) 1, bit, ih, Rat.pow_succ]
      grind
  unfold chain
  rw [e]
  have := bit_twice k
  grind only

end Pilot.Digit

-- 模块 Pilot.Affine


namespace Pilot.Digit
open Pilot.Exchange

variable {x y t f : Rat} {k d : Nat}

theorem Dyadic.add (a : Dyadic x) (b : Dyadic y) : Dyadic (x+y) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,(h.finer (by omega)).add (g.finer (by omega))⟩

theorem Dyadic.sub (a : Dyadic x) (b : Dyadic y) : Dyadic (x-y) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,(h.finer (by omega)).sub (g.finer (by omega))⟩

theorem model_dyadic (m : Model x) : Dyadic x := by
  obtain ⟨n,hn⟩ := m
  induction n with
  | zero =>
    rw [Stage] at hn
    rw [hn]; exact ⟨0,OnMesh.integer 0 0⟩
  | succ n ih =>
    rw [Stage] at hn
    rcases hn with h | ⟨w,v,_,rfl⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · refine ⟨0,?_⟩
      rw [value,show (n:Rat)+1-0 = (n:Rat)+1 by grind only]
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) 0
    · exact ⟨d,(mesh_iff v).mpr (Nat.le_refl _)⟩

theorem valid_half {v : List Nat} (h : Valid d v) : Valid (d+1) (v.map Nat.succ) := by
  induction v generalizing d with
  | nil => exact True.intro
  | cons i is ih => exact ⟨Nat.succ_le_succ h.1,ih h.2⟩

theorem value_half (v : List Nat) : 2 * value (v.map Nat.succ) = value v := by
  induction v with
  | nil => rw [List.map_nil,value]; grind only
  | cons i is ih =>
    rw [List.map_cons,value,value]
    have := bit_twice i
    grind only


theorem run_half (v : List Nat) (p : Nat) (a : Rat) :
    Run Model a (p+1) (v.map Nat.succ) ↔ Run Model a p v := by
  induction v generalizing p a with
  | nil => simp [Run]
  | cons i is ih =>
    rw [List.map_cons,Run,Run]
    simp only [List.map_eq_nil_iff,Nat.succ_sub_succ_eq_sub,ih]

theorem one_bit_below (m : Model x) (aligned : OnMesh x d) :
    Model (x+1-bit d) := by
  have v : Valid 0 [d] := ⟨Nat.zero_le _,True.intro⟩
  have eq : value [d] = bit d := by rw [value,value,Rat.add_zero]
  have h := (model_test m aligned v (by rw [eq])).mpr (Or.inl rfl)
  rwa [eq] at h




theorem block_test (s : Succ x y) (ax : OnMesh x d) (ay : OnMesh y d)
    (pos : 0 < f) (le : f ≤ bit d) :
    Model (y+1-(bit d+f)/2) ↔ Model (x+1-f) := by
  by_cases edge : f = bit d
  · rw [edge,show (bit d+bit d)/2=bit d by grind]
    exact iff_of_true (one_bit_below s.1 ay) (one_bit_below s.2.1 ax)
  by_cases ex : Model (y+1-(bit d+f)/2) ∨ Model (x+1-f)
  case neg => exact ⟨fun h => False.elim (ex (.inl h)),fun h => False.elim (ex (.inr h))⟩
  have df : Dyadic f := by
    rcases ex with m | m
    · have u := (model_dyadic (model_add_one s.1)).sub (model_dyadic m)
      have h := (u.add u).sub (show Dyadic (bit d) from ⟨d,OnMesh.bit_self d⟩)
      rwa [show y+1-(y+1-(bit d+f)/2)+(y+1-(y+1-(bit d+f)/2))-bit d = f by grind] at h
    · have h := (model_dyadic (model_add_one s.2.1)).sub (model_dyadic m)
      rwa [show x+1-(x+1-f) = f by grind only] at h
  have b := bit_mono (Nat.zero_le d)
  rw [bit] at b
  obtain ⟨v,hv,ev⟩ := expansion df (by grind only) (by grind only)
  have fine : Valid (d+1) v := by
    rcases tail_choices (d := d) (v := v) (by grind only) hv with e | e
    · rw [e,value,value,Rat.add_zero] at ev; grind only
    · exact e
  let w := (d+1) :: v.map Nat.succ
  have hw : Valid 0 w := ⟨Nat.zero_le _,valid_half fine⟩
  have ew : value w = (bit d+f)/2 := by
    have := value_half v
    have := bit_twice d
    unfold w
    rw [value]
    grind
  have hy : 0 < y := by have := s.2.2.1; have := nonneg s.2.1; grind only
  have test := model_test s.1 ay hw (by grind)
  have other := model_test s.2.1 ax hv (by grind only)
  rw [ew] at test
  rw [ev] at other
  rw [test,other]
  exact (run_pred s.2 hy 0 (d+1) (v.map Nat.succ)).trans (run_half v 0 x)

end Pilot.Digit

-- 模块 Pilot.Blocks



namespace Pilot.Digit
open Pilot.Exchange

variable {x t q : Rat} {k d : Nat}

theorem band {f : Rat} (pos : 0 < f) (le : f ≤ bit k) :
    ∃ d, k ≤ d ∧ bit (d+1) < f ∧ f ≤ bit d := by
  obtain ⟨m,km,h⟩ := fine_bit pos k
  induction m with
  | zero =>
    have := bit_mono km
    grind only
  | succ m ih =>
    by_cases a : f ≤ bit m
    · have : k ≤ m := by
        by_cases b : k ≤ m
        · exact b
        · have : k = m+1 := by omega
          subst k
          grind only
      exact ⟨m,this,h,a⟩
    · have : k ≤ m := by
        by_cases b : k ≤ m
        · exact b
        · have : k = m+1 := by omega
          subst k
          grind only
      exact ih this (by grind only)

structure Cell where
  base : Rat
  k : Nat
  d : Nat
  g : Gap base k
  kd : k+1 ≤ d

namespace Cell
variable (B : Cell)

def cap := B.base + 1
def top := B.base + bit (B.k+1) + 1
def left := B.top - bit B.d
def edge := B.top - bit (B.d+1)
def fixed := B.base + bit B.k - bit B.d
def child (r : Rat) := 2*r - 1 - B.fixed
def Contains (r : Rat) := B.left ≤ r ∧ r < B.edge

theorem base_mem : Model B.base := B.g.1.2.1

theorem bounds (ht : B.Contains t) : B.base+1 ≤ t ∧ t < B.top := by
  have := bit_mono B.kd
  have := bit_pos (B.d+1)
  unfold Contains left edge top at ht
  unfold top
  grind only

theorem large (ht : B.Contains t) : 1 ≤ t := by
  have := nonneg B.base_mem
  have := (B.bounds ht).1
  grind only

theorem maximal (ht : B.Contains t) (mx : Model x) (h : x+1 ≤ t) : x ≤ B.base := by
  by_cases a : B.base < x
  · have := B.g.1.le mx a
    have lt := (B.bounds ht).2
    unfold top at lt
    grind only
  · grind only

theorem fixed_mem : Model B.fixed := by
  have eq : B.fixed = chain B.base B.k (B.d-B.k) := by
    unfold fixed chain
    rw [Nat.add_sub_of_le (show B.k ≤ B.d by have := B.kd; omega)]
  rw [eq]
  exact (B.g.chain_succ _).2.1

theorem fixed_pos : 0 < B.fixed := by
  have := bit_lt (show B.k < B.d from B.kd)
  have := nonneg B.base_mem
  unfold fixed
  grind only

theorem formula (r : Rat) :
    B.cap - B.child r = 2*(B.top - r) - bit B.d := by
  have := bit_twice B.k
  unfold cap child top fixed
  grind only

theorem range (ht : B.Contains t) :
    B.cap - bit B.d ≤ B.child t ∧ B.child t < B.cap := by
  have := B.formula t
  have := bit_twice B.d
  unfold Contains left edge at ht
  grind only

theorem strict (ht : B.Contains t) :
    B.fixed ≤ B.child t ∧ B.child t < B.fixed+1 := by
  have := B.range ht
  have := bit_lt (show B.k < B.d from B.kd)
  have b := bit_mono (Nat.zero_le B.k)
  rw [bit] at b
  unfold fixed
  unfold cap at *
  grind only

theorem affine (ht : B.Contains t) : Model t ↔ Model (B.child t) := by
  have lim := B.range ht
  have ax := B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have eq := B.formula t
  have test := block_test (f := B.cap - B.child t) B.g.1 ax (ay.finer B.kd)
    (by grind only) (by grind only)
  change Model (B.top - (bit B.d + (B.cap-B.child t))/2) ↔
    Model (B.cap - (B.cap-B.child t)) at test
  rwa [show B.top - (bit B.d + (B.cap-B.child t))/2 = t by grind,
    show B.cap - (B.cap-B.child t) = B.child t by grind only] at test

theorem exists_cell (h : 1 ≤ t) : ∃ B : Cell, B.Contains t := by
  obtain ⟨x,mx,le,best⟩ := modelFloor (x := t-1) (by grind only)
  obtain ⟨k,g⟩ := gap_exists mx
  have pos : 0 < x + bit (k+1) + 1 - t := by
    by_cases a : x + bit (k+1) ≤ t-1
    · have := best _ g.1.1 a
      have := bit_pos (k+1)
      grind only
    · grind only
  obtain ⟨d,kd,lo,hi⟩ := band (k := k+1) pos (by grind only)
  refine ⟨⟨x,k,d,g,kd⟩,?_⟩
  change x + bit (k+1) + 1 - bit d ≤ t ∧ t < x + bit (k+1) + 1 - bit (d+1)
  grind only

theorem unique {D : Cell} (ht : B.Contains t) (hd : D.Contains t) : B = D := by
  have eb := Rat.le_antisymm (D.maximal hd B.base_mem (B.bounds ht).1)
    (B.maximal ht D.base_mem (D.bounds hd).1)
  have ek := B.g.unique (show Gap B.base D.k by rw [eb]; exact D.g)
  have et : B.top = D.top := by unfold top; rw [eb,ek]
  have ed : B.d = D.d := by
    unfold Contains left edge at ht hd
    by_cases l : B.d < D.d
    · have := bit_mono (show B.d+1 ≤ D.d from l)
      grind only
    by_cases r : D.d < B.d
    · have := bit_mono (show D.d+1 ≤ B.d from r)
      grind only
    omega
  cases B; cases D; simp_all only

end Cell
end Pilot.Digit

-- 模块 Pilot.Concrete




namespace Pilot.Digit
open Pilot.Exchange
variable {p q t : Rat}

noncomputable def cell (t : Rat) (h : 1 ≤ t) : Cell :=
  Classical.choose (Cell.exists_cell h)

theorem cell_spec (t : Rat) (h : 1 ≤ t) : (cell t h).Contains t :=
  Classical.choose_spec (Cell.exists_cell h)

noncomputable def A (t : Rat) : Rat :=
  if h : 1 ≤ t then (cell t h).child t else if t = 0 then 0 else 2*t-1

noncomputable def cap (t : Rat) : Rat :=
  if h : 1 ≤ t then (cell t h).cap else 1

def Wall (w : Rat) : Prop := Model (w-1)

theorem A_on (B : Cell) (ht : B.Contains t) : A t = B.child t := by
  have h := B.large ht
  rw [A, dite_eq_left h, ← B.unique ht (cell_spec t h)]

theorem cap_on (B : Cell) (ht : B.Contains t) : cap t = B.cap := by
  have h := B.large ht
  rw [cap, dite_eq_left h, ← B.unique ht (cell_spec t h)]

theorem A_zero : A 0 = 0 := by simp [A, show ¬ (1:Rat) ≤ 0 by decide]

theorem A_small (lt : t < 1) (pos : 0 < t) : A t = 2*t-1 := by
  rw [A, dite_eq_right (by grind only), ite_eq_right (by grind only)]

theorem splitA (mt : Model t) (pos : 0 < t) :
    ∃ c, Model c ∧ Model (A t) ∧ c ≤ A t ∧ A t < c+1 ∧ 2*t = c+A t+1 := by
  by_cases h : 1 ≤ t
  · obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [A_on B ht]
    exact ⟨B.fixed,B.fixed_mem,(B.affine ht).mp mt,(B.strict ht).1,
      (B.strict ht).2,by unfold Cell.child; grind only⟩
  have lt : t < 1 := by grind only
  rw [A_small lt pos]
  obtain ⟨d,e⟩ := (first_unit lt).mp mt
  cases d with
  | zero => rw [bit] at e; grind only
  | succ d =>
    have eq : 2*t-1 = 1-bit d := by have := bit_twice d; grind only
    have m : Model (2*t-1) := (first_unit (by grind only)).mpr ⟨d,eq⟩
    exact ⟨0,zero_model,m,nonneg m,by grind only,by grind only⟩

theorem positive_split (t : Rat) (mt : Model t) (pos : 0 < t) :
    ∃ c d, Split Model t c d := by
  obtain ⟨c,mc,ma,ca,ac,eq⟩ := splitA mt pos
  exact ⟨c,A t,mc,ma,by grind only,ac,eq⟩

theorem model_subset_fusible (mt : Model t) : Fusible t :=
  model_fusible positive_split mt

theorem model_eq_iff_closure :
    (∀ t, Model t ↔ Fusible t) ↔ ClosedUnderFusion Model :=
  equality_iff_closure positive_split

theorem child_mem (mt : Model t) : Model (A t) := by
  by_cases z : t = 0
  · rwa [z,A_zero,← z]
  have := nonneg mt
  exact (splitA mt (by grind only)).choose_spec.2.1

theorem child_lt (mt : Model t) (pos : 0 < t) : A t < t := by
  obtain ⟨c,_,_,_,_,_⟩ := splitA mt pos
  grind only

theorem modelBlocks : Blocks Model A cap Wall where
  nonneg := nonneg
  child := child_mem
  down := by
    intro p mp
    by_cases z : p = 0
    · rw [z,A_zero]
    have := nonneg mp
    have := child_lt mp (by grind only)
    grind only
  strict := child_lt
  small := by
    intro p q mp mq pq q1
    by_cases z : p = 0
    · rw [z,A_zero]; exact nonneg (child_mem mq)
    have := nonneg mp
    rw [A_small (by grind only) (by grind only), A_small q1 (by grind only)]
    grind only
  split := by
    intro p mp pos
    obtain ⟨c,mc,_,ca,ac,eq⟩ := splitA mp pos
    exact ⟨c,mc,ca,ac,eq⟩
  wall := by
    intro q _ h
    obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [cap_on B ht,Wall,Cell.cap,show B.base+1-1 = B.base by grind only]
    exact B.base_mem
  capLow := by
    intro q _ h
    obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [cap_on B ht,Cell.cap]
    have := nonneg B.base_mem
    grind only
  capMono := by
    intro p q _ _ h pq
    obtain ⟨B,hp⟩ := Cell.exists_cell h
    obtain ⟨D,hq⟩ := Cell.exists_cell (show 1 ≤ q by grind only)
    rw [cap_on B hp,cap_on D hq,Cell.cap,Cell.cap]
    have := (B.bounds hp).1
    have := D.maximal hq B.base_mem (by grind only)
    grind only
  block := by
    intro q _ h
    obtain ⟨B,hq⟩ := Cell.exists_cell h
    rw [A_on B hq,cap_on B hq]
    refine ⟨B.edge,hq.2,?_,?_,?_⟩
    · have := B.formula q
      have := bit_twice B.d
      unfold Cell.edge
      grind only
    · intro w mw qw
      have := (B.bounds hq).1
      have := B.g.1.le (show Model (w-1) from mw) (by grind only)
      have := bit_pos (B.d+1)
      unfold Cell.edge Cell.top
      grind only
    · intro t qt te
      have ht : B.Contains t := ⟨by have := hq.1; grind only,te⟩
      rw [A_on B ht]
      exact ⟨by unfold Cell.child; grind only,B.affine ht⟩

end Pilot.Digit

