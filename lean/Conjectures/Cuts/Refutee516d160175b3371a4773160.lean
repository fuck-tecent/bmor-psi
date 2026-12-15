import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Log

namespace QueueCheck

def every (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every P n && P n

theorem each {P : ℕ → Bool} {n : ℕ} (h : every P n = true) {i : ℕ} (hi : i < n) :
    P i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e|e
    · exact ih h.1 e
    · exact e.symm ▸ h.2

def block (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (a+k+1) * block a k

theorem block_eq (a k : ℕ) : block a k * a.factorial = (a+k).factorial := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Nat.mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]

def big : ℕ → ℕ
  | 0 => 1
  | i+1 => block (30*i) 30 * big i

theorem big_eq (i : ℕ) : big i = (30*i).factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [big, ih, Nat.mul_succ 30 i, block_eq]

def fac (d : ℕ) := if d == 1260 then big 42 else d.factorial

theorem fac_eq (d : ℕ) : fac d = d.factorial := by
  by_cases e : d = 1260
  · subst d; exact big_eq 42
  simp [fac, e]

def isp (x d : ℕ) := (2 ≤ x) && (d < x) && (x < (d+1)*(d+1)) &&
  (Nat.gcd x (fac d) == 1)

theorem isp_spec {x d : ℕ} (hd : 2 ≤ x → d < x) (hu : x < (d+1)*(d+1)) :
    isp x d = true ↔ Nat.Prime x := by
  simp only [isp, fac_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hx, _⟩, _⟩, hg⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hx, ?_⟩
    intro m hm hs hmx
    have hmd : m ≤ d := hs.trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hu))
    have h := Nat.dvd_gcd hmx (Nat.dvd_factorial (by omega) hmd)
    rw [hg] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  · intro hp
    refine ⟨⟨⟨hp.two_le, hd hp.two_le⟩, hu⟩, ?_⟩
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr (hd hp.two_le)) (hp.dvd_factorial.mp h))

def sm (x : ℕ) := (2 ≤ x) && isp x (min (x-1) 22)

theorem sm_spec {x : ℕ} (hx : x < 500) : sm x = true ↔ Nat.Prime x := by
  rcases lt_or_ge x 2 with h2|h2
  · simp [sm, Nat.not_le.mpr h2, show ¬ Nat.Prime x from fun hp => by have := hp.two_le; omega]
  simp only [sm, h2, decide_true, Bool.true_and]
  apply isp_spec (by omega)
  by_cases h : x ≤ 23
  · rw [min_eq_left (by omega)]
    by_cases e : x = 0
    · subst x; exact Nat.zero_lt_succ _
    rw [Nat.sub_add_cancel (by omega)]
    by_cases he : x = 1
    · subst x; exact False.elim (by omega)
    exact (Nat.lt_mul_self_iff.mpr (by omega))
  · rw [min_eq_right (by omega)]
    omega

def cnt (i : ℕ) : ℕ := (385548449952290394069247544172389705976941662483294745735551454609899702001893816381077092888821636244747139506636297507967885737339472869101798069163108354210167814410956634410089521099777530741069581668007834560950657353179647933355952637400251407408490131181332760528975448176271240026314595177727923864682104261680047370467132479089609805252531224238840779154217879211007500729068108829006924826408378221312879794575676819063333167341296719231136256153563037466605462791228958578071087510635110307913589371748304036565619426383040728406636394014631046364431901371519784209630290850398498060647703256563791817593321813998273292073796191121550849451908315099919894747039477166745103526298688269103885355397202263059946451417868408604222202269807904334225245690960374515229886471754823652509325371493533520152442400221243638025502810269873898559587260781533925078023263548449061721043273367867085653260248556221809395475385409468320450070046684295152234100647241820594269359874368673728550673919215051151241343965643314951278858064979375649389169193517056 >>> (7*(i))) % 128
def pr (i : ℕ) : ℕ := (23600053000765508873131180474436899093329190196841710005106586861799662982492681366577640145399696394278755521491898829493167210834316819503179134338308391158460433024953759066464472326734548986316824094897924255252957309770831900525202949 >>> (9*(i))) % 512
def pick (i : ℕ) : ℕ := (1004451165285435820094476018202985308716236304516320097107671217982141594877033996183383899099422120650762414991604027317079356218532 >>> (5*(i))) % 32
def val (t j : ℕ) : ℕ := (5495958512691569648962177486700426060008303879432937375963290633858815630491974414191705117749316564513866953031979456253242455999129759740426673032966793991717775179967343749522823006237168874907714379825585113020760210816795233634476432736672373110026570751396708096292455581949478404653820310230467850173051297518931883192605477648843794908226925985953711616730228576589891172698657635987612605031721088287399387550303907316961670436956885843329175331726325096299395068086446485710696579326825566834656572855829817645765646596814846152037786376682062461970028318168719642548350976181076531174404441176786097462018762197714686032032680365847428813000145371313416396669043506061807950450102429437244791218075046659746523709598554168348757923254912971802360615581229678390675423380426863933330327522702172399664785984060315931562021653578394823068723691394392948148002360858831462548569310898930603837386153177004746499894581609397698295213626718939614711924291766090075831479730069994847127095802928450940720601485862015801235929987591938876138203332134294126486354803400789606623987415888773350297848744999340493213186339556246868030317691528461820208293172250240793413340725822604080195168630326985799646224777711638384997421717904722228614696439884955495707400766446693890254161851804620969262824679889891362805069552393428341427738299428664490922624490734215325363935833438953721292384754550553362403647362483261707387759302067129020944316637343661471259855762460109172125288657375834290954902362444046438187825389339003156767144550622953577847484173378296477748579710336464670309717314311060911358709412325806568144683734600529071806459560443835492460681532901183891718464391286903560716036678193251873648609773561855088704067619944039675597025666260750182364678984622196508669844609832776465461828691292189515122282218903159916780122246363600205484318948776183288832715697401142468232178449181113670439178872542549756175624558463044489748129446135804358631210026840620508168465650036273907748662237143696626883432645513109801192095219950651873548729980337191532648943525231927629679666397589242289893421768432909205307371847190960930816 >>> (4*(20*t+j))) % 16

def ck (i : ℕ) := cnt (i+1) == cnt i + (if sm i then 1 else 0)
def batch (P : ℕ → Bool) (i : ℕ) := every (fun j => P (20*i+j)) 20

theorem batches {P : ℕ → Bool} {n i : ℕ} (h : every (batch P) n = true)
    (hi : i < 20*n) : P i = true := by
  have hb : batch P (i/20) = true := each h (by omega)
  unfold batch at hb
  have r := each hb (show i % 20 < 20 by omega)
  simpa only [Nat.div_add_mod] using r

theorem cc : every (batch ck) 24 = true := by rfl

def ok (t j : ℕ) := isp (1587608+2*j-pr t) 1260

def row (t : ℕ) :=
  (pr t < 464) && sm (pr t) && (cnt (pr t) == t+2) &&
  (pick t ≤ 20) && ((pick t == 20) || ok t (pick t)) &&
  every (fun j =>
    (val (t+1) j == val t j + (if pick t == j then 1 else 0)) &&
    (!ok t j || ((pick t < 20) && ((val t (pick t) < val t j) ||
      ((val t (pick t) == val t j) && (pick t ≤ j)))))) 20

theorem rows : every (fun i => every (fun j => row (8*i+j)) 8) 11 = true := by rfl

theorem countEq (i : ℕ) (hi : i < 464) : Nat.count Nat.Prime i = cnt i := by
  induction i with
  | zero => rw [Nat.count_zero]; rfl
  | succ i ih =>
    have e := batches cc (show i < 20*24 by omega)
    simp only [ck, beq_iff_eq, sm_spec (show i < 500 by omega)] at e
    rw [Nat.count_succ, ih (by omega), e]

theorem rowSpec {t : ℕ} (ht : t < 88) : row t = true := by
  have h := each rows (show t/8 < 11 by omega)
  have e := each h (show t % 8 < 8 by omega)
  simpa only [Nat.div_add_mod] using e

theorem okSpec {t j : ℕ} (hp : pr t < 464) (hj : j < 20) :
    ok t j = true ↔ Nat.Prime (1587608+2*j-pr t) := by
  apply isp_spec <;> omega

theorem init : every (fun j => val 0 j == 0) 20 = true := by rfl

end QueueCheck

open QueueCheck

theorem Conjectures.Cuts.Refutee516d160175b3371a4773160 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let T := k^2
        let ok := fun t j : ℕ => Nat.Prime (n+2*j-Nat.nth Nat.Prime (t+2))
        ∃ (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ),
          (∀ j < k, f 0 j = 0) ∧
          (∀ t < T, g t ≤ k ∧ (g t < k → ok t (g t)) ∧
            (∀ j < k, ok t j → g t < k ∧
              (f t (g t) < f t j ∨ (f t (g t) = f t j ∧ g t ≤ j))) ∧
            (∀ j < k, f (t+1) j = f t j + if g t = j then 1 else 0)) ∧
          (∀ t ≤ T, ∀ i < k, ∀ j < k, f t i ≤ f t j + 2*Nat.log 2 k) ∧
          ∀ j < k, k ≤ 2*f T j) := by
  intro H
  obtain ⟨f,g,h0,hs,hfair,_⟩ := H 20 (by omega) 1587608 (by omega) (by omega)
    ⟨793804, rfl⟩
  have trace (t : ℕ) (ht : t ≤ 88) : ∀ j < 20, f t j = val t j := by
    induction t with
    | zero =>
      intro j hj
      exact (h0 j hj).trans (beq_iff_eq.mp (each init hj)).symm
    | succ t ih =>
      specialize ih (by omega)
      have r := rowSpec (show t < 88 by omega)
      simp only [row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at r
      obtain ⟨⟨⟨⟨⟨hp,hsmp⟩,hc⟩,hb⟩,ha⟩,hr⟩ := r
      have hn := Nat.nth_count ((sm_spec (show pr t < 500 by omega)).mp hsmp)
      rw [countEq _ hp, hc] at hn
      have step := hs t (by omega)
      dsimp only at step
      rw [hn] at step
      obtain ⟨hg,hok,hmin,hnext⟩ := step
      have force (j : ℕ) (hj : j < 20) (hjok : Nat.Prime (1587608+2*j-pr t)) :
          pick t < 20 ∧ (val t (pick t) < val t j ∨
            (val t (pick t) = val t j ∧ pick t ≤ j)) := by
        have e := each hr hj
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          (okSpec hp hj).mpr hjok, Bool.not_true, Bool.false_eq_true, false_or] at e
        exact e.2
      have he : g t = pick t := by
        by_cases hgt : g t < 20
        · obtain ⟨hpt,h1⟩ := force _ hgt (hok hgt)
          have h2 := (hmin _ hpt ((okSpec hp hpt).mp (ha.resolve_left (by omega)))).2
          rw [ih _ hgt, ih _ hpt] at h2
          omega
        · by_cases hpt : pick t < 20
          · exact False.elim (hgt (hmin _ hpt ((okSpec hp hpt).mp (ha.resolve_left (by omega)))).1)
          omega
      intro j hj
      have e := each hr hj
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      have ee := e.1
      rw [hnext j hj, he, ih j hj, ee]
  have h := hfair 88 (by omega) 11 (by omega) 9 (by omega)
  rw [trace 88 (by omega) 11 (by omega), trace 88 (by omega) 9 (by omega)] at h
  exact (show ¬ val 88 11 ≤ val 88 9 + 2*Nat.log 2 20 from by
    change ¬ (10 : ℕ) ≤ 1 + 2*4
    omega) h
