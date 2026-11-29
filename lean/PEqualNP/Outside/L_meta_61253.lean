import PEqualNP.Defs

namespace PEqualNP.Outside.L61253.LRAT
noncomputable section
def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)
def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)
def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)
theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩
theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)
def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true
def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c
theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl
inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie
namespace Trie
def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t
def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t
def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel
def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r
theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h
theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1
theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1
theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2
theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩
end Trie
theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l
theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l
theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l
theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]
def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l
theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩
abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool
def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))
def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))
def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))
def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)
def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode
def stop : Cont := fun _ _ _ _ _ _ => false
def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks
def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w
def fuelW : Nat := 1024
def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words
def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e
def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B
def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))
def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))
def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0
def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0
def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0
def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0
def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0
section Soundness
variable (a : Nat → Bool)
def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true
def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false
def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail
def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)
theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩
def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q
theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])
theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h
          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)
theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x
theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk
theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h
theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩
theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩
theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'
theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht
theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))
end Soundness
theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h
theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h
theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h
theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h
theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h
def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w
def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words
def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks
end
end PEqualNP.Outside.L61253.LRAT

namespace PEqualNP.Outside.L61253

open PEqualNP.Outside.L61253.LRAT

inductive Src where
  | row : (Fin 5 → Bool) → Src
  | col : (Fin 5 → Bool) → Src
  | prev : Nat → Src

def srcLt (m : Nat) : Src → Prop
  | .row _ => True
  | .col _ => True
  | .prev j => j < m

def bop (op a b : Bool) : Bool :=
  if op then a && b else a || b

def evalSrc (f : Nat → Fin 5 → Fin 5 → Bool) : Src → Fin 5 → Fin 5 → Bool
  | .row a => fun u _ => a u
  | .col b => fun _ v => b v
  | .prev j => f j

structure Prog (k : Nat) where
  op : Fin k → Bool
  s1 : Fin k → Src
  s2 : Fin k → Src
  wf : ∀ i : Fin k, srcLt i.val (s1 i) ∧ srcLt i.val (s2 i)

def evalAt {k : Nat} (P : Prog k) : Nat → Nat → Fin 5 → Fin 5 → Bool
  | 0 => fun _ _ _ => false
  | m + 1 =>
    let prev := evalAt P m
    fun j =>
      if j = m then
        if h : m < k then
          fun u v => bop (P.op ⟨m, h⟩) (evalSrc prev (P.s1 ⟨m, h⟩) u v) (evalSrc prev (P.s2 ⟨m, h⟩) u v)
        else fun _ _ => false
      else prev j

def val {k : Nat} (P : Prog k) (j : Nat) : Fin 5 → Fin 5 → Bool :=
  evalAt P k j

lemma evalAt_eq_of_lt {k : Nat} (P : Prog k) :
    ∀ {m n j : Nat}, j < m → m ≤ n → evalAt P n j = evalAt P m j := by
  intro m n j hjm hmn
  induction n with
  | zero => omega
  | succ n' ih =>
    by_cases h : m = n' + 1
    · subst h; rfl
    · have hmn' : m ≤ n' := by omega
      have hne : j ≠ n' := by omega
      change (if j = n' then _ else evalAt P n' j) = evalAt P m j
      simp only [hne, ↓reduceIte]
      exact ih hmn'

lemma evalSrc_congr {f g : Nat → Fin 5 → Fin 5 → Bool} {m : Nat} {s : Src}
    (hs : srcLt m s) (heq : ∀ j, j < m → f j = g j) :
    evalSrc f s = evalSrc g s := by
  cases s with
  | row a => rfl
  | col b => rfl
  | prev j => exact heq j hs

lemma evalAt_self {k : Nat} (P : Prog k) (m : Nat) (hm : m < k) (u v : Fin 5) :
    evalAt P (m + 1) m u v =
      bop (P.op ⟨m, hm⟩) (evalSrc (evalAt P m) (P.s1 ⟨m, hm⟩) u v)
        (evalSrc (evalAt P m) (P.s2 ⟨m, hm⟩) u v) := by
  simp [evalAt, hm]

lemma val_eq {k : Nat} (P : Prog k) (i : Fin k) (u v : Fin 5) :
    val P i.val u v =
      bop (P.op i) (evalSrc (val P) (P.s1 i) u v) (evalSrc (val P) (P.s2 i) u v) := by
  have h1 : val P i.val = evalAt P (i.val + 1) i.val :=
    evalAt_eq_of_lt P (Nat.lt_succ_self i.val) (Nat.succ_le_of_lt i.isLt)
  rw [h1, evalAt_self P i.val i.isLt u v]
  have hcongr : ∀ j, j < i.val → evalAt P i.val j = val P j := fun j hj =>
    (evalAt_eq_of_lt P hj (Nat.le_of_lt i.isLt)).symm
  rw [evalSrc_congr (P.wf i).1 hcongr, evalSrc_congr (P.wf i).2 hcongr]

def targetVal (u v : Fin 5) : Bool :=
  Nat.testBit 30905409 (5 * u.val + v.val)

def targetSet : Set (Fin 5 × Fin 5) :=
  {p : Fin 5 × Fin 5 | Nat.testBit 30905409 (5 * p.1.val + p.2.val) = true}

def baseSets : Set (Set (Fin 5 × Fin 5)) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

def stepSet (A : Set (Set (Fin 5 × Fin 5)))
    (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) :
    Set (Set (Fin 5 × Fin 5)) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

noncomputable def toFn (S : Set (Fin 5 × Fin 5)) (u v : Fin 5) : Bool :=
  @decide ((u, v) ∈ S) (Classical.propDecidable _)

lemma toFn_true_iff (S : Set (Fin 5 × Fin 5)) (u v : Fin 5) :
    toFn S u v = true ↔ (u, v) ∈ S :=
  @decide_eq_true_iff ((u, v) ∈ S) (Classical.propDecidable _)

lemma toFn_targetSet (u v : Fin 5) : toFn targetSet u v = targetVal u v := by
  apply Bool.eq_iff_iff.mpr
  rw [toFn_true_iff]
  rfl

def InReach {k : Nat} (P : Prog k) (f : Fin 5 → Fin 5 → Bool) : Prop :=
  ∃ s : Src, srcLt k s ∧ ∀ u v, evalSrc (val P) s u v = f u v

def emptyProg : Prog 0 where
  op := fun i => Fin.elim0 i
  s1 := fun i => Fin.elim0 i
  s2 := fun i => Fin.elim0 i
  wf := fun i => Fin.elim0 i

def snocProg {k : Nat} (P : Prog k) (op : Bool) (s1 s2 : Src)
    (h1 : srcLt k s1) (h2 : srcLt k s2) : Prog (k + 1) where
  op := fun i => if h : i.val < k then P.op ⟨i.val, h⟩ else op
  s1 := fun i => if h : i.val < k then P.s1 ⟨i.val, h⟩ else s1
  s2 := fun i => if h : i.val < k then P.s2 ⟨i.val, h⟩ else s2
  wf := by
    intro i
    by_cases h : i.val < k
    · simp only [h, dite_true]; exact P.wf ⟨i.val, h⟩
    · have heq : i.val = k := by omega
      simp only [h, dite_false]
      rw [heq]; exact ⟨h1, h2⟩

lemma evalAt_snoc_lt {k : Nat} (P : Prog k) (op : Bool) (s1 s2 : Src)
    (h1 : srcLt k s1) (h2 : srcLt k s2) :
    ∀ m, m ≤ k → ∀ j, j < m → evalAt (snocProg P op s1 s2 h1 h2) m j = evalAt P m j := by
  intro m hm
  induction m with
  | zero => intro j hj; omega
  | succ m' ih =>
    intro j hj
    by_cases hjm : j = m'
    · subst hjm
      have hmk : j < k := by omega
      have hmk1 : j < k + 1 := by omega
      funext u v
      rw [evalAt_self (snocProg P op s1 s2 h1 h2) j hmk1 u v, evalAt_self P j hmk u v]
      have ho : (snocProg P op s1 s2 h1 h2).op ⟨j, hmk1⟩ = P.op ⟨j, hmk⟩ := by simp [snocProg, hmk]
      have hs1' : (snocProg P op s1 s2 h1 h2).s1 ⟨j, hmk1⟩ = P.s1 ⟨j, hmk⟩ := by simp [snocProg, hmk]
      have hs2' : (snocProg P op s1 s2 h1 h2).s2 ⟨j, hmk1⟩ = P.s2 ⟨j, hmk⟩ := by simp [snocProg, hmk]
      rw [ho, hs1', hs2']
      have hcongr : ∀ r, r < j → evalAt (snocProg P op s1 s2 h1 h2) j r = evalAt P j r :=
        fun r hr => ih (by omega) r hr
      rw [evalSrc_congr (P.wf ⟨j, hmk⟩).1 hcongr, evalSrc_congr (P.wf ⟨j, hmk⟩).2 hcongr]
    · change (if j = m' then _ else evalAt (snocProg P op s1 s2 h1 h2) m' j) =
        (if j = m' then _ else evalAt P m' j)
      simp only [hjm, ↓reduceIte]
      exact ih (by omega) j (by omega)

lemma val_snoc_lt {k : Nat} (P : Prog k) (op : Bool) (s1 s2 : Src)
    (h1 : srcLt k s1) (h2 : srcLt k s2) {j : Nat} (hj : j < k) :
    val (snocProg P op s1 s2 h1 h2) j = val P j := by
  unfold val
  rw [evalAt_eq_of_lt _ hj (Nat.le_succ k)]
  exact evalAt_snoc_lt P op s1 s2 h1 h2 k (Nat.le_refl k) j hj

lemma val_snoc_last {k : Nat} (P : Prog k) (op : Bool) (s1 s2 : Src)
    (h1 : srcLt k s1) (h2 : srcLt k s2) (u v : Fin 5) :
    val (snocProg P op s1 s2 h1 h2) k u v =
      bop op (evalSrc (val P) s1 u v) (evalSrc (val P) s2 u v) := by
  rw [val_eq (snocProg P op s1 s2 h1 h2) ⟨k, Nat.lt_succ_self k⟩ u v]
  have ho : (snocProg P op s1 s2 h1 h2).op ⟨k, Nat.lt_succ_self k⟩ = op := by simp [snocProg]
  have hs1' : (snocProg P op s1 s2 h1 h2).s1 ⟨k, Nat.lt_succ_self k⟩ = s1 := by simp [snocProg]
  have hs2' : (snocProg P op s1 s2 h1 h2).s2 ⟨k, Nat.lt_succ_self k⟩ = s2 := by simp [snocProg]
  rw [ho, hs1', hs2']
  have hcongr : ∀ j, j < k → val (snocProg P op s1 s2 h1 h2) j = val P j :=
    fun j hj => val_snoc_lt P op s1 s2 h1 h2 hj
  rw [evalSrc_congr h1 hcongr, evalSrc_congr h2 hcongr]

lemma srcLt_mono {m n : Nat} (hmn : m ≤ n) {s : Src} (hs : srcLt m s) : srcLt n s := by
  cases s with
  | row _ => trivial
  | col _ => trivial
  | prev j => exact Nat.lt_of_lt_of_le hs hmn

lemma foldl_to_prog :
    ∀ (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool))
      (A : Set (Set (Fin 5 × Fin 5))) (m : Nat) (P : Prog m),
      (∀ X ∈ A, InReach P (toFn X)) →
      ∃ k, k ≤ m + gs.length ∧ ∃ Q : Prog k, ∀ X ∈ gs.foldl stepSet A, InReach Q (toFn X) := by
  intro gs
  induction gs with
  | nil =>
    intro A m P hA
    exact ⟨m, by simp, P, hA⟩
  | cons g gs ih =>
    intro A m P hA
    by_cases hmem : g.1 ∈ A ∧ g.2.1 ∈ A
    · obtain ⟨s1, hs1, hv1⟩ := hA g.1 hmem.1
      obtain ⟨s2, hs2, hv2⟩ := hA g.2.1 hmem.2
      let P' := snocProg P g.2.2 s1 s2 hs1 hs2
      have hA' : ∀ X ∈ stepSet A g, InReach P' (toFn X) := by
        intro X hX
        rcases hX with hX | ⟨_, _, rfl⟩
        · obtain ⟨s, hs, hv⟩ := hA X hX
          refine ⟨s, srcLt_mono (Nat.le_succ m) hs, fun u v => ?_⟩
          rw [evalSrc_congr hs (fun j hj => val_snoc_lt P g.2.2 s1 s2 hs1 hs2 hj)]
          exact hv u v
        · refine ⟨.prev m, Nat.lt_succ_self m, fun u v => ?_⟩
          show val P' m u v = toFn (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) u v
          rw [val_snoc_last P g.2.2 s1 s2 hs1 hs2 u v, hv1 u v, hv2 u v]
          cases g.2.2
          · apply Bool.eq_iff_iff.mpr
            simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, toFn_true_iff, Set.mem_union]
          · apply Bool.eq_iff_iff.mpr
            simp only [bop, ↓reduceIte, Bool.and_eq_true, toFn_true_iff, Set.mem_inter_iff]
      obtain ⟨k, hk, Q, hQ⟩ := ih (stepSet A g) (m + 1) P' hA'
      exact ⟨k, by simp only [List.length_cons]; omega, Q, hQ⟩
    · have hA' : ∀ X ∈ stepSet A g, InReach P (toFn X) := by
        intro X hX
        rcases hX with hX | ⟨h1, h2, _⟩
        · exact hA X hX
        · exact False.elim (hmem ⟨h1, h2⟩)
      obtain ⟨k, hk, Q, hQ⟩ := ih (stepSet A g) m P hA'
      exact ⟨k, by simp only [List.length_cons]; omega, Q, hQ⟩

def truncProg {k : Nat} (P : Prog k) (m : Nat) (hm : m ≤ k) : Prog m where
  op := fun i => P.op ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  s1 := fun i => P.s1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  s2 := fun i => P.s2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  wf := fun i => P.wf ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

lemma evalAt_trunc {k : Nat} (P : Prog k) (m : Nat) (hm : m ≤ k) :
    ∀ n, n ≤ m → ∀ j, j < n → evalAt (truncProg P m hm) n j = evalAt P n j := by
  intro n hn
  induction n with
  | zero => intro j hj; omega
  | succ n' ih =>
    intro j hj
    by_cases hjm : j = n'
    · subst hjm
      have hnm : j < m := by omega
      have hnk : j < k := by omega
      funext u v
      rw [evalAt_self (truncProg P m hm) j hnm u v, evalAt_self P j hnk u v]
      have ho : (truncProg P m hm).op ⟨j, hnm⟩ = P.op ⟨j, hnk⟩ := rfl
      have hs1' : (truncProg P m hm).s1 ⟨j, hnm⟩ = P.s1 ⟨j, hnk⟩ := rfl
      have hs2' : (truncProg P m hm).s2 ⟨j, hnm⟩ = P.s2 ⟨j, hnk⟩ := rfl
      rw [ho, hs1', hs2']
      have hcongr : ∀ r, r < j → evalAt (truncProg P m hm) j r = evalAt P j r :=
        fun r hr => ih (by omega) r hr
      rw [evalSrc_congr (P.wf ⟨j, hnk⟩).1 hcongr, evalSrc_congr (P.wf ⟨j, hnk⟩).2 hcongr]
    · change (if j = n' then _ else evalAt (truncProg P m hm) n' j) =
        (if j = n' then _ else evalAt P n' j)
      simp only [hjm, ↓reduceIte]
      exact ih (by omega) j (by omega)

lemma val_trunc {k : Nat} (P : Prog k) (m : Nat) (hm : m ≤ k) {j : Nat} (hj : j < m) :
    val (truncProg P m hm) j = val P j := by
  unfold val
  rw [evalAt_trunc P m hm m (Nat.le_refl m) j hj]
  exact (evalAt_eq_of_lt P hj hm).symm

def ComputesT (k : Nat) : Prop :=
  0 < k ∧ ∃ P : Prog k, ∀ u v, val P (k - 1) u v = targetVal u v

lemma target_not_row (a : Fin 5 → Bool) : ¬ (∀ u v, a u = targetVal u v) := by
  intro h
  have h0 : a 0 = targetVal 0 0 := h 0 0
  have h1 : a 0 = targetVal 0 1 := h 0 1
  have : targetVal 0 0 = targetVal 0 1 := h0.symm.trans h1
  revert this; decide

lemma target_not_col (b : Fin 5 → Bool) : ¬ (∀ u v, b v = targetVal u v) := by
  intro h
  have h0 : b 0 = targetVal 0 0 := h 0 0
  have h1 : b 0 = targetVal 1 0 := h 1 0
  have : targetVal 0 0 = targetVal 1 0 := h0.symm.trans h1
  revert this; decide

lemma exists_computesT
    (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool))
    (hlen : gs.length ≤ 6)
    (hmem : targetSet ∈ gs.foldl stepSet baseSets) :
    ∃ k, k ≤ 6 ∧ ComputesT k := by
  have hbase : ∀ X ∈ baseSets, InReach emptyProg (toFn X) := by
    intro X hX
    rcases hX with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨.row (fun u => @decide (u ∈ a) (Classical.propDecidable _)), trivial, fun u v => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [toFn_true_iff]
      exact @decide_eq_true_iff (u ∈ a) (Classical.propDecidable _)
    · refine ⟨.col (fun v => @decide (v ∈ b) (Classical.propDecidable _)), trivial, fun u v => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [toFn_true_iff]
      exact @decide_eq_true_iff (v ∈ b) (Classical.propDecidable _)
  obtain ⟨k, hk, Q, hQ⟩ := foldl_to_prog gs baseSets 0 emptyProg hbase
  obtain ⟨s, hs, hv⟩ := hQ targetSet hmem
  cases s with
  | row a =>
    exact False.elim (target_not_row a (fun u v => (hv u v).trans (toFn_targetSet u v)))
  | col b =>
    exact False.elim (target_not_col b (fun u v => (hv u v).trans (toFn_targetSet u v)))
  | prev j =>
    have hj : j < k := hs
    refine ⟨j + 1, by omega, Nat.succ_pos j, truncProg Q (j + 1) (Nat.succ_le_of_lt hj), fun u v => ?_⟩
    simp only [Nat.add_sub_cancel]
    rw [val_trunc Q (j + 1) (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j)]
    exact (hv u v).trans (toFn_targetSet u v)

def MinimalT {k : Nat} (P : Prog k) : Prop :=
  0 < k ∧ (∀ u v, val P (k - 1) u v = targetVal u v) ∧ ∀ m, m < k → ¬ ComputesT m

def shiftSrc (d : Nat) (rep : Src) : Src → Src
  | .row a => .row a
  | .col b => .col b
  | .prev j => if j < d then .prev j else if j = d then rep else .prev (j - 1)

lemma delIdx_lt {k d i : Nat} (hd : d < k) (hi : i < k - 1) :
    (if i < d then i else i + 1) < k := by
  split_ifs <;> omega

def delGateProg {k : Nat} (P : Prog k) (d : Nat) (hd : d < k) (rep : Src)
    (hrep : srcLt d rep) : Prog (k - 1) where
  op := fun i => P.op ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩
  s1 := fun i => shiftSrc d rep (P.s1 ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩)
  s2 := fun i => shiftSrc d rep (P.s2 ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩)
  wf := by
    intro i
    have hwf := P.wf ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩
    constructor
    · cases hs : P.s1 ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩ with
      | row a => trivial
      | col b => trivial
      | prev j =>
        rw [hs] at hwf
        have hj : j < (if i.val < d then i.val else i.val + 1) := hwf.1
        simp only [shiftSrc]
        split_ifs with h1 h2
        · show j < i.val; split_ifs at hj <;> omega
        · subst j
          have hdi : d ≤ i.val := by split_ifs at hj <;> omega
          exact srcLt_mono hdi hrep
        · show j - 1 < i.val; split_ifs at hj <;> omega
    · cases hs : P.s2 ⟨if i.val < d then i.val else i.val + 1, delIdx_lt hd i.isLt⟩ with
      | row a => trivial
      | col b => trivial
      | prev j =>
        rw [hs] at hwf
        have hj : j < (if i.val < d then i.val else i.val + 1) := hwf.2
        simp only [shiftSrc]
        split_ifs with h1 h2
        · show j < i.val; split_ifs at hj <;> omega
        · subst j
          have hdi : d ≤ i.val := by split_ifs at hj <;> omega
          exact srcLt_mono hdi hrep
        · show j - 1 < i.val; split_ifs at hj <;> omega

lemma val_delGate {k : Nat} (P : Prog k) (d : Nat) (hd : d < k) (rep : Src)
    (hrep : srcLt d rep)
    (huse : ∀ m (hm : m < k), d < m → (P.s1 ⟨m, hm⟩ = .prev d ∨ P.s2 ⟨m, hm⟩ = .prev d) →
      ∀ u v, evalSrc (val P) rep u v = val P d u v) :
    ∀ i, i < k - 1 → val (delGateProg P d hd rep hrep) i = val P (if i < d then i else i + 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    funext u v
    rw [val_eq (delGateProg P d hd rep hrep) ⟨i, hi⟩ u v]
    have hidx : (if i < d then i else i + 1) < k := delIdx_lt hd hi
    rw [val_eq P ⟨if i < d then i else i + 1, hidx⟩ u v]
    have ho : (delGateProg P d hd rep hrep).op ⟨i, hi⟩ = P.op ⟨if i < d then i else i + 1, hidx⟩ := rfl
    have hs1 : (delGateProg P d hd rep hrep).s1 ⟨i, hi⟩ = shiftSrc d rep (P.s1 ⟨if i < d then i else i + 1, hidx⟩) := rfl
    have hs2 : (delGateProg P d hd rep hrep).s2 ⟨i, hi⟩ = shiftSrc d rep (P.s2 ⟨if i < d then i else i + 1, hidx⟩) := rfl
    rw [ho, hs1, hs2]
    have hev : ∀ s : Src, srcLt (if i < d then i else i + 1) s →
        (s = .prev d → d < (if i < d then i else i + 1) →
          evalSrc (val P) rep u v = val P d u v) →
        evalSrc (val (delGateProg P d hd rep hrep)) (shiftSrc d rep s) u v =
          evalSrc (val P) s u v := by
      intro s hs hsd
      cases s with
      | row a => rfl
      | col b => rfl
      | prev j =>
        have hj : j < (if i < d then i else i + 1) := hs
        simp only [shiftSrc]
        split_ifs with h1 h2
        · show val (delGateProg P d hd rep hrep) j u v = val P j u v
          have hji : j < i := by split_ifs at hj <;> omega
          rw [ih j hji (by omega)]
          simp [h1]
        · subst j
          have hdi : d < (if i < d then i else i + 1) := hj
          have hcongr : ∀ r, r < d → val (delGateProg P d hd rep hrep) r = val P r := by
            intro r hr
            have hri : r < i := by split_ifs at hj <;> omega
            rw [ih r hri (by omega)]
            simp [hr]
          rw [evalSrc_congr hrep hcongr]
          exact hsd rfl hdi
        · show val (delGateProg P d hd rep hrep) (j - 1) u v = val P j u v
          have hj1i : j - 1 < i := by split_ifs at hj <;> omega
          rw [ih (j - 1) hj1i (by omega)]
          have hnot : ¬ (j - 1 < d) := by omega
          have hadd : j - 1 + 1 = j := by omega
          simp [hnot, hadd]
    have hwf := P.wf ⟨if i < d then i else i + 1, hidx⟩
    rw [hev _ hwf.1 (fun h1 h2 => huse _ hidx h2 (Or.inl h1) u v),
        hev _ hwf.2 (fun h1 h2 => huse _ hidx h2 (Or.inr h1) u v)]

lemma minimal_no_equiv {k : Nat} {P : Prog k} (hmin : MinimalT P)
    (d : Nat) (hd : d < k) (rep : Src) (hrep : srcLt d rep)
    (heq : ∀ u v, evalSrc (val P) rep u v = val P d u v) : False := by
  by_cases hlast : d = k - 1
  · subst hlast
    cases rep with
    | row a =>
      exact target_not_row a (fun u v => (heq u v).trans (hmin.2.1 u v))
    | col b =>
      exact target_not_col b (fun u v => (heq u v).trans (hmin.2.1 u v))
    | prev j =>
      have hj : j < k - 1 := hrep
      apply hmin.2.2 (j + 1) (by omega)
      refine ⟨Nat.succ_pos j, truncProg P (j + 1) (by omega), fun u v => ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [val_trunc P (j + 1) (by omega) (Nat.lt_succ_self j)]
      exact (heq u v).trans (hmin.2.1 u v)
  · have hlt : d < k - 1 := by omega
    have hpos : 0 < k - 1 := by omega
    apply hmin.2.2 (k - 1) (by omega)
    refine ⟨hpos, delGateProg P d hd rep hrep, fun u v => ?_⟩
    have hval := val_delGate P d hd rep hrep (fun _ _ _ _ => heq) (k - 2) (by omega)
    have hnot : ¬ (k - 2 < d) := by omega
    have hidx : k - 1 - 1 = k - 2 := by omega
    have hidx2 : k - 2 + 1 = k - 1 := by omega
    rw [hidx, hval]
    simp only [hnot, ↓reduceIte, hidx2]
    exact hmin.2.1 u v

lemma minimal_used {k : Nat} {P : Prog k} (hmin : MinimalT P) (d : Nat) (hd : d < k - 1) :
    ∃ m : Fin k, d < m.val ∧ (P.s1 m = .prev d ∨ P.s2 m = .prev d) := by
  apply Classical.byContradiction
  intro hno
  have hpos : 0 < k - 1 := by omega
  apply hmin.2.2 (k - 1) (by omega)
  refine ⟨hpos, delGateProg P d (by omega) (.row (fun _ => false)) trivial, fun u v => ?_⟩
  have huse : ∀ m (hm : m < k), d < m →
      (P.s1 ⟨m, hm⟩ = .prev d ∨ P.s2 ⟨m, hm⟩ = .prev d) →
      ∀ u' v', evalSrc (val P) (.row (fun _ => false)) u' v' = val P d u' v' := by
    intro m hm hdm hor
    exact False.elim (hno ⟨⟨m, hm⟩, hdm, hor⟩)
  have hval := val_delGate P d (by omega) (.row (fun _ => false)) trivial huse (k - 2) (by omega)
  have hnot : ¬ (k - 2 < d) := by omega
  have hidx : k - 1 - 1 = k - 2 := by omega
  have hidx2 : k - 2 + 1 = k - 1 := by omega
  rw [hidx, hval]
  simp only [hnot, ↓reduceIte, hidx2]
  exact hmin.2.1 u v

lemma minimal_no_row_row {k : Nat} {P : Prog k} (hmin : MinimalT P) (i : Fin k)
    (a b : Fin 5 → Bool) : ¬ (P.s1 i = .row a ∧ P.s2 i = .row b) := by
  rintro ⟨h1, h2⟩
  apply minimal_no_equiv hmin i.val i.isLt (.row (fun u => bop (P.op i) (a u) (b u))) trivial
  intro u v
  rw [val_eq P i u v, h1, h2]
  rfl

lemma minimal_no_col_col {k : Nat} {P : Prog k} (hmin : MinimalT P) (i : Fin k)
    (a b : Fin 5 → Bool) : ¬ (P.s1 i = .col a ∧ P.s2 i = .col b) := by
  rintro ⟨h1, h2⟩
  apply minimal_no_equiv hmin i.val i.isLt (.col (fun v => bop (P.op i) (a v) (b v))) trivial
  intro u v
  rw [val_eq P i u v, h1, h2]
  rfl

lemma minimal_no_self {k : Nat} {P : Prog k} (hmin : MinimalT P) (i : Fin k) (a : Nat) :
    ¬ (P.s1 i = .prev a ∧ P.s2 i = .prev a) := by
  rintro ⟨h1, h2⟩
  have ha : a < i.val := by have := (P.wf i).1; rw [h1] at this; exact this
  apply minimal_no_equiv hmin i.val i.isLt (.prev a) ha
  intro u v
  rw [val_eq P i u v, h1, h2]
  simp only [evalSrc]
  cases P.op i <;> cases val P a u v <;> rfl

lemma bop_comm (op x y : Bool) : bop op x y = bop op y x := by
  cases op <;> cases x <;> cases y <;> rfl

lemma bop_absorb_eq (op x y : Bool) : bop op x (bop op x y) = bop op x y := by
  cases op <;> cases x <;> cases y <;> rfl

lemma bop_absorb_ne (op1 op2 x y : Bool) (h : op1 ≠ op2) : bop op1 x (bop op2 x y) = x := by
  cases op1 <;> cases op2 <;> cases x <;> cases y <;> simp_all [bop]

lemma minimal_no_absorb {k : Nat} {P : Prog k} (hmin : MinimalT P) (i : Fin k)
    (a b : Nat) (h1 : (P.s1 i = .prev a ∧ P.s2 i = .prev b) ∨ (P.s1 i = .prev b ∧ P.s2 i = .prev a))
    (hb : b < k) (hread : P.s1 ⟨b, hb⟩ = .prev a ∨ P.s2 ⟨b, hb⟩ = .prev a) : False := by
  have ha_lt_i : a < i.val := by
    rcases h1 with ⟨hs, _⟩ | ⟨_, hs⟩
    · have := (P.wf i).1; rw [hs] at this; exact this
    · have := (P.wf i).2; rw [hs] at this; exact this
  have hb_lt_i : b < i.val := by
    rcases h1 with ⟨_, hs⟩ | ⟨hs, _⟩
    · have := (P.wf i).2; rw [hs] at this; exact this
    · have := (P.wf i).1; rw [hs] at this; exact this
  have h_i_val : ∀ u v, val P i.val u v = bop (P.op i) (val P a u v) (val P b u v) := by
    intro u v
    rw [val_eq P i u v]
    rcases h1 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · rw [hs1, hs2]; rfl
    · rw [hs1, hs2]; exact bop_comm _ _ _
  have h_b_val : ∃ z : Fin 5 → Fin 5 → Bool, ∀ u v, val P b u v = bop (P.op ⟨b, hb⟩) (val P a u v) (z u v) := by
    rcases hread with hr | hr
    · refine ⟨evalSrc (val P) (P.s2 ⟨b, hb⟩), fun u v => ?_⟩
      rw [val_eq P ⟨b, hb⟩ u v, hr]; rfl
    · refine ⟨evalSrc (val P) (P.s1 ⟨b, hb⟩), fun u v => ?_⟩
      rw [val_eq P ⟨b, hb⟩ u v, hr]; exact bop_comm _ _ _
  obtain ⟨z, hz⟩ := h_b_val
  by_cases heqop : P.op i = P.op ⟨b, hb⟩
  · apply minimal_no_equiv hmin i.val i.isLt (.prev b) hb_lt_i
    intro u v
    show val P b u v = val P i.val u v
    rw [h_i_val u v, hz u v, heqop, bop_absorb_eq]
  · apply minimal_no_equiv hmin i.val i.isLt (.prev a) ha_lt_i
    intro u v
    show val P a u v = val P i.val u v
    rw [h_i_val u v, hz u v, bop_absorb_ne _ _ _ _ heqop]

lemma target_row_has_false (u : Fin 5) : ∃ v : Fin 5, targetVal u v = false := by
  fin_cases u
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨1, by decide⟩

lemma target_row_has_true (u : Fin 5) : ∃ v : Fin 5, targetVal u v = true := by
  fin_cases u
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma target_col_has_false (v : Fin 5) : ∃ u : Fin 5, targetVal u v = false := by
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma target_col_has_true (v : Fin 5) : ∃ u : Fin 5, targetVal u v = true := by
  fin_cases v
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩

lemma stripe_le_target_false_row (a : Fin 5 → Bool)
    (h : ∀ u v, a u = true → targetVal u v = true) : ∀ u, a u = false := by
  intro u
  cases ha : a u
  · rfl
  · obtain ⟨v, hv⟩ := target_row_has_false u
    have := h u v ha
    rw [hv] at this
    cases this

lemma stripe_le_target_false_col (b : Fin 5 → Bool)
    (h : ∀ u v, b v = true → targetVal u v = true) : ∀ v, b v = false := by
  intro v
  cases hb : b v
  · rfl
  · obtain ⟨u, hu⟩ := target_col_has_false v
    have := h u v hb
    rw [hu] at this
    cases this

lemma target_le_stripe_true_row (a : Fin 5 → Bool)
    (h : ∀ u v, targetVal u v = true → a u = true) : ∀ u, a u = true := by
  intro u
  obtain ⟨v, hv⟩ := target_row_has_true u
  exact h u v hv

lemma target_le_stripe_true_col (b : Fin 5 → Bool)
    (h : ∀ u v, targetVal u v = true → b v = true) : ∀ v, b v = true := by
  intro v
  obtain ⟨u, hu⟩ := target_col_has_true v
  exact h u v hu

lemma minimal_last_no_base {k : Nat} {P : Prog k} (hmin : MinimalT P) :
    let last : Fin k := ⟨k - 1, by have := hmin.1; omega⟩
    (∃ i, P.s1 last = .prev i) ∧ (∃ j, P.s2 last = .prev j) := by
  have hk := hmin.1
  let last : Fin k := ⟨k - 1, by omega⟩
  have h1 : ∀ (s1 s2 : Src),
      ((P.s1 last = s1 ∧ P.s2 last = s2) ∨ (P.s1 last = s2 ∧ P.s2 last = s1)) →
      srcLt (k - 1) s2 →
      (∃ a, s1 = .row a) ∨ (∃ b, s1 = .col b) → False := by
    intro s1 s2 hpair hs2 hbase
    have hlast_eq : ∀ u v, bop (P.op last) (evalSrc (val P) s1 u v) (evalSrc (val P) s2 u v) = targetVal u v := by
      intro u v
      have := (val_eq P last u v).symm.trans (hmin.2.1 u v)
      rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at this; exact this
      · rw [e1, e2] at this
        rw [← this]; exact bop_comm _ _ _
    cases ho : P.op last
    · have hle : ∀ u v, evalSrc (val P) s1 u v = true → targetVal u v = true := by
        intro u v hs1
        have := hlast_eq u v
        rw [ho, hs1] at this
        simpa [bop] using this
      have hzero : ∀ u v, evalSrc (val P) s1 u v = false := by
        rcases hbase with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · intro u v; exact stripe_le_target_false_row a hle u
        · intro u v; exact stripe_le_target_false_col b hle v
      apply minimal_no_equiv hmin (k - 1) (by omega) s2 hs2
      intro u v
      have := hlast_eq u v
      rw [ho, hzero u v] at this
      simp only [bop, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at this
      exact this.trans (hmin.2.1 u v).symm
    · have hge : ∀ u v, targetVal u v = true → evalSrc (val P) s1 u v = true := by
        intro u v ht
        have := hlast_eq u v
        rw [ho] at this
        simp only [bop, ↓reduceIte] at this
        have : (evalSrc (val P) s1 u v && evalSrc (val P) s2 u v) = true := this.trans ht
        exact (Bool.and_eq_true _ _).mp this |>.1
      have hone : ∀ u v, evalSrc (val P) s1 u v = true := by
        rcases hbase with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · intro u v; exact target_le_stripe_true_row a hge u
        · intro u v; exact target_le_stripe_true_col b hge v
      apply minimal_no_equiv hmin (k - 1) (by omega) s2 hs2
      intro u v
      have := hlast_eq u v
      rw [ho, hone u v] at this
      simp only [bop, ↓reduceIte, Bool.true_and] at this
      exact this.trans (hmin.2.1 u v).symm
  constructor
  · cases hs : P.s1 last with
    | row a => exact False.elim (h1 (.row a) (P.s2 last) (Or.inl ⟨hs, rfl⟩) (P.wf last).2 (Or.inl ⟨a, rfl⟩))
    | col b => exact False.elim (h1 (.col b) (P.s2 last) (Or.inl ⟨hs, rfl⟩) (P.wf last).2 (Or.inr ⟨b, rfl⟩))
    | prev i => exact ⟨i, rfl⟩
  · cases hs : P.s2 last with
    | row a => exact False.elim (h1 (.row a) (P.s1 last) (Or.inr ⟨rfl, hs⟩) (P.wf last).1 (Or.inl ⟨a, rfl⟩))
    | col b => exact False.elim (h1 (.col b) (P.s1 last) (Or.inr ⟨rfl, hs⟩) (P.wf last).1 (Or.inr ⟨b, rfl⟩))
    | prev j => exact ⟨j, rfl⟩

def substSrc (i : Nat) (c : Bool) : Src → Src
  | .row a => .row a
  | .col b => .col b
  | .prev j => if j = i then .row (fun _ => c) else .prev j

def substProg {k : Nat} (P : Prog k) (i : Nat) (c : Bool) : Prog k where
  op := P.op
  s1 := fun m => if i < m.val ∧ m.val < k - 1 then substSrc i c (P.s1 m) else P.s1 m
  s2 := fun m => if i < m.val ∧ m.val < k - 1 then substSrc i c (P.s2 m) else P.s2 m
  wf := by
    intro m
    have hwf := P.wf m
    constructor
    · split_ifs with h
      · cases hs : P.s1 m with
        | row a => trivial
        | col b => trivial
        | prev j =>
          rw [hs] at hwf
          simp only [substSrc]
          split_ifs
          · trivial
          · exact hwf.1
      · exact hwf.1
    · split_ifs with h
      · cases hs : P.s2 m with
        | row a => trivial
        | col b => trivial
        | prev j =>
          rw [hs] at hwf
          simp only [substSrc]
          split_ifs
          · trivial
          · exact hwf.2
      · exact hwf.2

lemma val_subst_le {k : Nat} (P : Prog k) (i : Nat) (c : Bool) :
    ∀ m, m < k → m ≤ i → val (substProg P i c) m = val P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk hmi
    funext u v
    rw [val_eq (substProg P i c) ⟨m, hmk⟩ u v, val_eq P ⟨m, hmk⟩ u v]
    have hnot : ¬ (i < m ∧ m < k - 1) := by omega
    have ho : (substProg P i c).op ⟨m, hmk⟩ = P.op ⟨m, hmk⟩ := rfl
    have hs1 : (substProg P i c).s1 ⟨m, hmk⟩ = P.s1 ⟨m, hmk⟩ := by simp [substProg, hnot]
    have hs2 : (substProg P i c).s2 ⟨m, hmk⟩ = P.s2 ⟨m, hmk⟩ := by simp [substProg, hnot]
    rw [ho, hs1, hs2]
    have hcongr : ∀ j, j < m → val (substProg P i c) j = val P j :=
      fun j hj => ih j hj (by omega) (by omega)
    rw [evalSrc_congr (P.wf ⟨m, hmk⟩).1 hcongr, evalSrc_congr (P.wf ⟨m, hmk⟩).2 hcongr]

lemma val_subst_eq {k : Nat} (P : Prog k) (i : Nat) (c : Bool) (u v : Fin 5)
    (hval : val P i u v = c) :
    ∀ m, m < k - 1 → val (substProg P i c) m u v = val P m u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk
    by_cases hmi : m ≤ i
    · rw [val_subst_le P i c m (by omega) hmi]
    · rw [val_eq (substProg P i c) ⟨m, by omega⟩ u v, val_eq P ⟨m, by omega⟩ u v]
      have hcond : i < m ∧ m < k - 1 := by omega
      have ho : (substProg P i c).op ⟨m, by omega⟩ = P.op ⟨m, by omega⟩ := rfl
      have hs1 : (substProg P i c).s1 ⟨m, by omega⟩ = substSrc i c (P.s1 ⟨m, by omega⟩) := by simp [substProg, hcond]
      have hs2 : (substProg P i c).s2 ⟨m, by omega⟩ = substSrc i c (P.s2 ⟨m, by omega⟩) := by simp [substProg, hcond]
      rw [ho, hs1, hs2]
      have hev : ∀ s : Src, srcLt m s →
          evalSrc (val (substProg P i c)) (substSrc i c s) u v = evalSrc (val P) s u v := by
        intro s hs
        cases s with
        | row a => rfl
        | col b => rfl
        | prev j =>
          have hj : j < m := hs
          simp only [substSrc]
          split_ifs with hji
          · subst hji; exact hval.symm
          · exact ih j hj (by omega)
      rw [hev _ (P.wf ⟨m, by omega⟩).1, hev _ (P.wf ⟨m, by omega⟩).2]

def permSrc (inv : Nat → Nat) : Src → Src
  | .row a => .row a
  | .col b => .col b
  | .prev j => .prev (inv j)

def permProg {k : Nat} (P : Prog k) (p inv : Nat → Nat)
    (hp : ∀ i, i < k → p i < k)
    (hinv_lt : ∀ i (hi : i < k), ∀ j, j < p i →
      (P.s1 ⟨p i, hp i hi⟩ = .prev j ∨ P.s2 ⟨p i, hp i hi⟩ = .prev j) → inv j < i) :
    Prog k where
  op := fun i => P.op ⟨p i.val, hp i.val i.isLt⟩
  s1 := fun i => permSrc inv (P.s1 ⟨p i.val, hp i.val i.isLt⟩)
  s2 := fun i => permSrc inv (P.s2 ⟨p i.val, hp i.val i.isLt⟩)
  wf := by
    intro i
    have hwf := P.wf ⟨p i.val, hp i.val i.isLt⟩
    constructor
    · cases hs : P.s1 ⟨p i.val, hp i.val i.isLt⟩ with
      | row a => trivial
      | col b => trivial
      | prev j =>
        rw [hs] at hwf
        exact hinv_lt i.val i.isLt j hwf.1 (Or.inl hs)
    · cases hs : P.s2 ⟨p i.val, hp i.val i.isLt⟩ with
      | row a => trivial
      | col b => trivial
      | prev j =>
        rw [hs] at hwf
        exact hinv_lt i.val i.isLt j hwf.2 (Or.inr hs)

lemma val_permProg {k : Nat} (P : Prog k) (p inv : Nat → Nat)
    (hp : ∀ i, i < k → p i < k)
    (hpinv : ∀ j, j < k → p (inv j) = j)
    (hinv_lt : ∀ i (hi : i < k), ∀ j, j < p i →
      (P.s1 ⟨p i, hp i hi⟩ = .prev j ∨ P.s2 ⟨p i, hp i hi⟩ = .prev j) → inv j < i) :
    ∀ i, i < k → val (permProg P p inv hp hinv_lt) i = val P (p i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    funext u v
    rw [val_eq (permProg P p inv hp hinv_lt) ⟨i, hi⟩ u v, val_eq P ⟨p i, hp i hi⟩ u v]
    have ho : (permProg P p inv hp hinv_lt).op ⟨i, hi⟩ = P.op ⟨p i, hp i hi⟩ := rfl
    have hs1 : (permProg P p inv hp hinv_lt).s1 ⟨i, hi⟩ = permSrc inv (P.s1 ⟨p i, hp i hi⟩) := rfl
    have hs2 : (permProg P p inv hp hinv_lt).s2 ⟨i, hi⟩ = permSrc inv (P.s2 ⟨p i, hp i hi⟩) := rfl
    rw [ho, hs1, hs2]
    have hev : ∀ s : Src, srcLt (p i) s →
        (∀ j, s = .prev j → inv j < i) →
        evalSrc (val (permProg P p inv hp hinv_lt)) (permSrc inv s) u v =
          evalSrc (val P) s u v := by
      intro s hs hlt
      cases s with
      | row a => rfl
      | col b => rfl
      | prev j =>
        show val (permProg P p inv hp hinv_lt) (inv j) u v = val P j u v
        have hij : inv j < i := hlt j rfl
        rw [ih (inv j) hij (by omega), hpinv j (Nat.lt_trans hs (hp i hi))]
    have hwf := P.wf ⟨p i, hp i hi⟩
    rw [hev _ hwf.1 (fun j hj => hinv_lt i hi j (by rw [hj] at hwf; exact hwf.1) (Or.inl hj)),
        hev _ hwf.2 (fun j hj => hinv_lt i hi j (by rw [hj] at hwf; exact hwf.2) (Or.inr hj))]

def swapLast {k : Nat} (P : Prog k) : Prog k where
  op := P.op
  s1 := fun m => if m.val = k - 1 then P.s2 m else P.s1 m
  s2 := fun m => if m.val = k - 1 then P.s1 m else P.s2 m
  wf := by
    intro m
    split_ifs
    · exact ⟨(P.wf m).2, (P.wf m).1⟩
    · exact P.wf m

lemma val_swapLast {k : Nat} (P : Prog k) : ∀ m, m < k → val (swapLast P) m = val P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    funext u v
    rw [val_eq (swapLast P) ⟨m, hm⟩ u v, val_eq P ⟨m, hm⟩ u v]
    have hcongr : ∀ j, j < m → val (swapLast P) j = val P j := fun j hj => ih j hj (by omega)
    have ho : (swapLast P).op ⟨m, hm⟩ = P.op ⟨m, hm⟩ := rfl
    by_cases hlast : m = k - 1
    · have hs1 : (swapLast P).s1 ⟨m, hm⟩ = P.s2 ⟨m, hm⟩ := by simp [swapLast, hlast]
      have hs2 : (swapLast P).s2 ⟨m, hm⟩ = P.s1 ⟨m, hm⟩ := by simp [swapLast, hlast]
      rw [ho, hs1, hs2, evalSrc_congr (P.wf ⟨m, hm⟩).2 hcongr, evalSrc_congr (P.wf ⟨m, hm⟩).1 hcongr]
      exact bop_comm _ _ _
    · have hs1 : (swapLast P).s1 ⟨m, hm⟩ = P.s1 ⟨m, hm⟩ := by simp [swapLast, hlast]
      have hs2 : (swapLast P).s2 ⟨m, hm⟩ = P.s2 ⟨m, hm⟩ := by simp [swapLast, hlast]
      rw [ho, hs1, hs2, evalSrc_congr (P.wf ⟨m, hm⟩).1 hcongr, evalSrc_congr (P.wf ⟨m, hm⟩).2 hcongr]

lemma minimal_normal_last {k : Nat} (P : Prog k) (hmin : MinimalT P) :
    3 ≤ k ∧ ∃ Q : Prog k, MinimalT Q ∧
      Q.s1 ⟨k - 1, by have := hmin.1; omega⟩ = .prev (k - 3) ∧
      Q.s2 ⟨k - 1, by have := hmin.1; omega⟩ = .prev (k - 2) ∧
      Q.s1 ⟨k - 2, by have := hmin.1; omega⟩ ≠ .prev (k - 3) ∧
      Q.s2 ⟨k - 2, by have := hmin.1; omega⟩ ≠ .prev (k - 3) := by
  have hk := hmin.1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := minimal_last_no_base hmin
  have ha_lt : a < k - 1 := by have := (P.wf ⟨k - 1, by omega⟩).1; rw [ha] at this; exact this
  have hb_lt : b < k - 1 := by have := (P.wf ⟨k - 1, by omega⟩).2; rw [hb] at this; exact this
  have hab : a ≠ b := by
    intro heq; subst heq
    exact minimal_no_self hmin ⟨k - 1, by omega⟩ a ⟨ha, hb⟩
  have hk3 : 3 ≤ k := by omega
  have hused := minimal_used hmin (k - 2) (by omega)
  obtain ⟨m, hdm, hmuse⟩ := hused
  have hm_eq : m = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
  rw [hm_eq] at hmuse
  have hP0 : ∃ P0 : Prog k, MinimalT P0 ∧ ∃ i, i < k - 2 ∧
      P0.s1 ⟨k - 1, by omega⟩ = .prev i ∧ P0.s2 ⟨k - 1, by omega⟩ = .prev (k - 2) := by
    rcases hmuse with h1 | h2
    · rw [ha] at h1
      have ha_eq : a = k - 2 := by injection h1
      refine ⟨swapLast P, ⟨hk, fun u v => by rw [val_swapLast P (k - 1) (by omega)]; exact hmin.2.1 u v, hmin.2.2⟩,
        b, by omega, ?_, ?_⟩
      · simp [swapLast, hb]
      · simp [swapLast, ha, ha_eq]
    · rw [hb] at h2
      have hb_eq : b = k - 2 := by injection h2
      exact ⟨P, hmin, a, by omega, ha, by rw [hb, hb_eq]⟩
  obtain ⟨P0, hmin0, i, hi, hs1, hs2⟩ := hP0
  let c := P0.op ⟨k - 1, by omega⟩
  let P1 := substProg P0 i c
  have hmin1 : MinimalT P1 := by
    refine ⟨hk, fun u v => ?_, hmin0.2.2⟩
    rw [val_eq P1 ⟨k - 1, by omega⟩ u v]
    have hnot : ¬ (i < k - 1 ∧ k - 1 < k - 1) := by omega
    have ho : P1.op ⟨k - 1, by omega⟩ = P0.op ⟨k - 1, by omega⟩ := rfl
    have h1s : P1.s1 ⟨k - 1, by omega⟩ = .prev i := by simp [P1, substProg, hnot, hs1]
    have h2s : P1.s2 ⟨k - 1, by omega⟩ = .prev (k - 2) := by simp [P1, substProg, hnot, hs2]
    rw [ho, h1s, h2s]
    simp only [evalSrc]
    have hlast0 := (val_eq P0 ⟨k - 1, by omega⟩ u v).symm.trans (hmin0.2.1 u v)
    rw [hs1, hs2] at hlast0
    simp only [evalSrc] at hlast0
    have hsub_i : val P1 i = val P0 i := val_subst_le P0 i c i (by omega) (Nat.le_refl i)
    rw [hsub_i]
    cases hvi : val P0 i u v
    · rw [hvi] at hlast0
      cases hc : c
      · have h1 := val_subst_eq P0 i c u v (hvi.trans hc.symm) (k - 2) (by omega)
        change bop (P0.op ⟨k - 1, by omega⟩) false (val (substProg P0 i c) (k - 2) u v) = targetVal u v
        rw [h1]; exact hlast0
      · have hop : P0.op ⟨k - 1, by omega⟩ = true := hc
        rw [hop] at hlast0 ⊢
        simpa [bop] using hlast0
    · rw [hvi] at hlast0
      cases hc : c
      · have hop : P0.op ⟨k - 1, by omega⟩ = false := hc
        rw [hop] at hlast0 ⊢
        simpa [bop] using hlast0
      · have h1 := val_subst_eq P0 i c u v (hvi.trans hc.symm) (k - 2) (by omega)
        change bop (P0.op ⟨k - 1, by omega⟩) true (val (substProg P0 i c) (k - 2) u v) = targetVal u v
        rw [h1]; exact hlast0
  have hP1_noread : ∀ m (hm : m < k), i < m → m < k - 1 →
      P1.s1 ⟨m, hm⟩ ≠ .prev i ∧ P1.s2 ⟨m, hm⟩ ≠ .prev i := by
    intro m hm him hml
    have hcond : i < m ∧ m < k - 1 := ⟨him, hml⟩
    constructor
    · simp only [P1, substProg, hcond, and_self, ↓reduceIte]
      cases P0.s1 ⟨m, hm⟩ with
      | row _ => simp [substSrc]
      | col _ => simp [substSrc]
      | prev j =>
        simp only [substSrc]
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]; intro heq; exact hji (by injection heq)
    · simp only [P1, substProg, hcond, and_self, ↓reduceIte]
      cases P0.s2 ⟨m, hm⟩ with
      | row _ => simp [substSrc]
      | col _ => simp [substSrc]
      | prev j =>
        simp only [substSrc]
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]; intro heq; exact hji (by injection heq)
  let p : Nat → Nat := fun x =>
    if x < i then x else if x < k - 3 then x + 1 else if x = k - 3 then i else x
  let inv : Nat → Nat := fun y =>
    if y < i then y else if y = i then k - 3 else if y < k - 2 then y - 1 else y
  have hp : ∀ x, x < k → p x < k := by
    intro x hx; simp only [p]; split_ifs <;> omega
  have hpinv : ∀ y, y < k → p (inv y) = y := by
    intro y hy; simp only [p, inv]; split_ifs <;> omega
  have hinv_lt : ∀ x (hx : x < k), ∀ j, j < p x →
      (P1.s1 ⟨p x, hp x hx⟩ = .prev j ∨ P1.s2 ⟨p x, hp x hx⟩ = .prev j) → inv j < x := by
    intro x hx j hj hread
    by_cases hxi : x < i
    · have hpx : p x = x := by simp only [p]; split_ifs <;> omega
      rw [hpx] at hj
      simp only [inv]; split_ifs <;> omega
    · by_cases hxk3 : x < k - 3
      · have hpx : p x = x + 1 := by simp only [p]; split_ifs <;> omega
        rw [hpx] at hj
        have hne : j ≠ i := by
          intro heq; subst heq
          have hn := hP1_noread (x + 1) (by omega) (by omega) (by omega)
          have hfin : (⟨p x, hp x hx⟩ : Fin k) = ⟨x + 1, by omega⟩ := by ext; exact hpx
          rw [hfin] at hread
          rcases hread with hr | hr
          · exact hn.1 hr
          · exact hn.2 hr
        simp only [inv]; split_ifs <;> omega
      · by_cases hxeq : x = k - 3
        · have hpx : p x = i := by simp only [p]; split_ifs <;> omega
          rw [hpx] at hj
          simp only [inv]; split_ifs <;> omega
        · by_cases hxk2 : x = k - 2
          · subst hxk2
            have hpx : p (k - 2) = k - 2 := by simp only [p]; split_ifs <;> omega
            rw [hpx] at hj
            have hne : j ≠ i := by
              intro heq; subst heq
              have hn := hP1_noread (k - 2) (by omega) (by omega) (by omega)
              have hfin : (⟨p (k - 2), hp (k - 2) hx⟩ : Fin k) = ⟨k - 2, by omega⟩ := by ext; exact hpx
              rw [hfin] at hread
              rcases hread with hr | hr
              · exact hn.1 hr
              · exact hn.2 hr
            simp only [inv]; split_ifs <;> omega
          · have hxk1 : x = k - 1 := by omega
            subst hxk1
            have hpx : p (k - 1) = k - 1 := by simp only [p]; split_ifs <;> omega
            rw [hpx] at hj
            simp only [inv]; split_ifs <;> omega
  let Q := permProg P1 p inv hp hinv_lt
  have hp_last : p (k - 1) = k - 1 := by simp only [p]; split_ifs <;> omega
  have hp_k2 : p (k - 2) = k - 2 := by simp only [p]; split_ifs <;> omega
  have hinv_i : inv i = k - 3 := by simp only [inv]; split_ifs <;> omega
  have hinv_k2 : inv (k - 2) = k - 2 := by simp only [inv]; split_ifs <;> omega
  refine ⟨hk3, Q, ⟨hk, fun u v => ?_, hmin1.2.2⟩, ?_, ?_, ?_, ?_⟩
  · rw [val_permProg P1 p inv hp hpinv hinv_lt (k - 1) (by omega), hp_last]
    exact hmin1.2.1 u v
  · show permSrc inv (P1.s1 ⟨p (k - 1), _⟩) = .prev (k - 3)
    have hnot : ¬ (i < k - 1 ∧ k - 1 < k - 1) := by omega
    simp only [hp_last, P1, substProg, hnot, ↓reduceIte, hs1, permSrc, hinv_i]
  · show permSrc inv (P1.s2 ⟨p (k - 1), _⟩) = .prev (k - 2)
    have hnot : ¬ (i < k - 1 ∧ k - 1 < k - 1) := by omega
    simp only [hp_last, P1, substProg, hnot, ↓reduceIte, hs2, permSrc, hinv_k2]
  · show permSrc inv (P1.s1 ⟨p (k - 2), _⟩) ≠ .prev (k - 3)
    simp only [hp_k2]
    intro heq
    cases hs : P1.s1 ⟨k - 2, by omega⟩ with
    | row _ => rw [hs] at heq; simp [permSrc] at heq
    | col _ => rw [hs] at heq; simp [permSrc] at heq
    | prev j =>
      rw [hs] at heq
      have hj : j < k - 2 := by have := (P1.wf ⟨k - 2, by omega⟩).1; rw [hs] at this; exact this
      have hij : inv j = k - 3 := by simp [permSrc] at heq; exact heq
      have hji : j = i := by
        have := hpinv j (by omega)
        rw [hij] at this
        have hpk3 : p (k - 3) = i := by simp only [p]; split_ifs <;> omega
        rw [hpk3] at this; exact this.symm
      subst hji
      exact (hP1_noread (k - 2) (by omega) hi (by omega)).1 hs
  · show permSrc inv (P1.s2 ⟨p (k - 2), _⟩) ≠ .prev (k - 3)
    simp only [hp_k2]
    intro heq
    cases hs : P1.s2 ⟨k - 2, by omega⟩ with
    | row _ => rw [hs] at heq; simp [permSrc] at heq
    | col _ => rw [hs] at heq; simp [permSrc] at heq
    | prev j =>
      rw [hs] at heq
      have hj : j < k - 2 := by have := (P1.wf ⟨k - 2, by omega⟩).2; rw [hs] at this; exact this
      have hij : inv j = k - 3 := by simp [permSrc] at heq; exact heq
      have hji : j = i := by
        have := hpinv j (by omega)
        rw [hij] at this
        have hpk3 : p (k - 3) = i := by simp only [p]; split_ifs <;> omega
        rw [hpk3] at this; exact this.symm
      subst hji
      exact (hP1_noread (k - 2) (by omega) hi (by omega)).2 hs

def NoFullRow (M : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ u : Fin 5, ∃ v : Fin 5, M u v = false

def NoFullCol (M : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ v : Fin 5, ∃ u : Fin 5, M u v = false

def LeFn (Z M : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ u v : Fin 5, Z u v = true → M u v = true

def IsStripe (f : Fin 5 → Fin 5 → Bool) : Prop :=
  (∃ a : Fin 5 → Bool, ∀ u v, f u v = a u) ∨ (∃ b : Fin 5 → Bool, ∀ u v, f u v = b v)

def IsGate1 (f : Fin 5 → Fin 5 → Bool) : Prop :=
  ∃ (op : Bool) (a b : Fin 5 → Bool), ∀ u v, f u v = bop op (a u) (b v)

def IsGate2 (f : Fin 5 → Fin 5 → Bool) : Prop :=
  IsGate1 f ∨ ∃ (op : Bool) (s g : Fin 5 → Fin 5 → Bool),
    IsStripe s ∧ IsGate1 g ∧ ∀ u v, f u v = bop op (s u v) (g u v)

def RectCover (M Z : Fin 5 → Fin 5 → Bool) (r : Nat) : Prop :=
  ∃ rs : List ((Fin 5 → Bool) × (Fin 5 → Bool)),
    rs.length ≤ r ∧
    (∀ rc ∈ rs, ∀ u v, (rc.1 u && rc.2 v) = true → M u v = true) ∧
    (∀ u v, Z u v = true → ∃ rc ∈ rs, rc.1 u = true ∧ rc.2 v = true)

lemma rectCover_mono {M Z : Fin 5 → Fin 5 → Bool} {r r' : Nat}
    (hrr : r ≤ r') (h : RectCover M Z r) : RectCover M Z r' := by
  obtain ⟨rs, hlen, hsub, hcov⟩ := h
  exact ⟨rs, Nat.le_trans hlen hrr, hsub, hcov⟩

lemma rectCover_sub {M Z1 Z2 : Fin 5 → Fin 5 → Bool} {r : Nat}
    (h12 : LeFn Z1 Z2) (h : RectCover M Z2 r) : RectCover M Z1 r := by
  obtain ⟨rs, hlen, hsub, hcov⟩ := h
  exact ⟨rs, hlen, hsub, fun u v hz => hcov u v (h12 u v hz)⟩

lemma rectCover_or {M Z1 Z2 : Fin 5 → Fin 5 → Bool} {r1 r2 : Nat}
    (h1 : RectCover M Z1 r1) (h2 : RectCover M Z2 r2) :
    RectCover M (fun u v => Z1 u v || Z2 u v) (r1 + r2) := by
  obtain ⟨rs1, hl1, hs1, hc1⟩ := h1
  obtain ⟨rs2, hl2, hs2, hc2⟩ := h2
  refine ⟨rs1 ++ rs2, by simp [List.length_append]; omega, ?_, ?_⟩
  · intro rc hrc u v htrue
    rcases List.mem_append.mp hrc with hm | hm
    · exact hs1 rc hm u v htrue
    · exact hs2 rc hm u v htrue
  · intro u v hz
    rcases (Bool.or_eq_true _ _).mp hz with hz1 | hz2
    · obtain ⟨rc, hm, ha, hb⟩ := hc1 u v hz1
      exact ⟨rc, List.mem_append_left rs2 hm, ha, hb⟩
    · obtain ⟨rc, hm, ha, hb⟩ := hc2 u v hz2
      exact ⟨rc, List.mem_append_right rs1 hm, ha, hb⟩

lemma rectCover_rect {M : Fin 5 → Fin 5 → Bool} (a b : Fin 5 → Bool)
    (h : LeFn (fun u v => a u && b v) M) :
    RectCover M (fun u v => a u && b v) 1 := by
  refine ⟨[(a, b)], by simp, ?_, ?_⟩
  · intro rc hrc u v ht
    have heq : rc = (a, b) := by simpa using hrc
    subst heq; exact h u v ht
  · intro u v ht
    obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp ht
    exact ⟨(a, b), by simp, ha, hb⟩

lemma rectCover_stripe {M S : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hS : IsStripe S) (hle : LeFn S M) : RectCover M S 0 := by
  refine ⟨[], by simp, by simp, ?_⟩
  intro u v hsu
  rcases hS with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨v0, hv0⟩ := hR u
    have h1 : S u v0 = true := by rw [ha u v0, ← ha u v]; exact hsu
    have h2 := hle u v0 h1
    rw [hv0] at h2; cases h2
  · obtain ⟨u0, hu0⟩ := hC v
    have h1 : S u0 v = true := by rw [hb u0 v, ← hb u v]; exact hsu
    have h2 := hle u0 v h1
    rw [hu0] at h2; cases h2

lemma isGate1_of_stripe {S : Fin 5 → Fin 5 → Bool} (hS : IsStripe S) : IsGate1 S := by
  rcases hS with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨true, a, fun _ => true, fun u v => by rw [ha u v]; simp [bop]⟩
  · exact ⟨true, fun _ => true, b, fun u v => by rw [hb u v]; simp [bop]⟩

lemma isGate1_of_bop_stripes (op : Bool) {s1 s2 : Fin 5 → Fin 5 → Bool}
    (h1 : IsStripe s1) (h2 : IsStripe s2) :
    IsGate1 (fun u v => bop op (s1 u v) (s2 u v)) := by
  rcases h1 with ⟨a1, ha1⟩ | ⟨b1, hb1⟩ <;> rcases h2 with ⟨a2, ha2⟩ | ⟨b2, hb2⟩
  · exact isGate1_of_stripe (Or.inl ⟨fun u => bop op (a1 u) (a2 u), fun u v => by dsimp only; rw [ha1, ha2]⟩)
  · exact ⟨op, a1, b2, fun u v => by dsimp only; rw [ha1, hb2]⟩
  · refine ⟨op, a2, b1, fun u v => ?_⟩
    dsimp only; rw [hb1, ha2]; cases op <;> simp [bop, Bool.and_comm, Bool.or_comm]
  · exact isGate1_of_stripe (Or.inr ⟨fun v => bop op (b1 v) (b2 v), fun u v => by dsimp only; rw [hb1, hb2]⟩)

lemma rc_gate1 {M f : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hf : IsGate1 f) (hle : LeFn f M) : RectCover M f 1 := by
  obtain ⟨op, a, b, heq⟩ := hf
  cases op
  · have ha : LeFn (fun u _ => a u) M := fun u v hu => hle u v (by dsimp only at hu; rw [heq]; simp [bop, hu])
    have hb : LeFn (fun _ v => b v) M := fun u v hv => hle u v (by dsimp only at hv; rw [heq]; simp [bop, hv])
    have h0 := rectCover_or (rectCover_stripe hR hC (Or.inl ⟨a, fun _ _ => rfl⟩) ha)
      (rectCover_stripe hR hC (Or.inr ⟨b, fun _ _ => rfl⟩) hb)
    exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq] at ht; simpa [bop] using ht) h0)
  · have hrect := rectCover_rect a b (fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); rw [heq]; simpa [bop] using ht))
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq] at ht; simpa [bop] using ht) hrect

lemma rc_rect_inter_gate1 {M f : Fin 5 → Fin 5 → Bool} (a b : Fin 5 → Bool)
    (hf : IsGate1 f) (hle : LeFn (fun u v => (a u && b v) && f u v) M) :
    RectCover M (fun u v => (a u && b v) && f u v) 2 := by
  obtain ⟨op, c, d, heq⟩ := hf
  cases op
  · have h1 : LeFn (fun u v => (a u && c u) && b v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
      revert ht; cases a u <;> cases b v <;> cases c u <;> simp [bop]
    have h2 : LeFn (fun u v => a u && (b v && d v)) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
      revert ht; cases a u <;> cases b v <;> cases d v <;> simp [bop]
    have hu := rectCover_or (rectCover_rect (fun u => a u && c u) b h1)
      (rectCover_rect a (fun v => b v && d v) h2)
    refine rectCover_sub (fun u v ht => ?_) hu
    (try dsimp only at ht); (try dsimp only); rw [heq] at ht
    revert ht; cases a u <;> cases b v <;> cases c u <;> cases d v <;> simp [bop]
  · have h1 : LeFn (fun u v => (a u && c u) && (b v && d v)) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
      revert ht; cases a u <;> cases b v <;> cases c u <;> cases d v <;> simp [bop]
    refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
      (rectCover_rect (fun u => a u && c u) (fun v => b v && d v) h1))
    (try dsimp only at ht); (try dsimp only); rw [heq] at ht
    revert ht; cases a u <;> cases b v <;> cases c u <;> cases d v <;> simp [bop]

lemma rc_stripe_gate1 {M S f : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (op : Bool) (hS : IsStripe S) (hf : IsGate1 f)
    (hle : LeFn (fun u v => bop op (S u v) (f u v)) M) :
    RectCover M (fun u v => bop op (S u v) (f u v)) 1 := by
  cases op
  · have hS_le : LeFn S M := fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); simp [bop, ht])
    have hf_le : LeFn f M := fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); simp [bop, ht])
    have hu := rectCover_or (rectCover_stripe hR hC hS hS_le) (rc_gate1 hR hC hf hf_le)
    exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => ht) hu)
  · obtain ⟨op0, a, b, heq⟩ := hf
    rcases hS with ⟨c, hc⟩ | ⟨c, hc⟩
    · cases op0
      · have h1 : LeFn (fun u _ => c u && a u) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c u <;> cases a u <;> simp [bop]
        have h2 : LeFn (fun u v => c u && b v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c u <;> cases b v <;> simp [bop]
        have hu := rectCover_or (rectCover_stripe hR hC (Or.inl ⟨fun u => c u && a u, fun _ _ => rfl⟩) h1)
          (rectCover_rect c b h2)
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq] at ht
        revert ht; cases c u <;> cases a u <;> cases b v <;> simp [bop]
      · have h1 : LeFn (fun u v => (c u && a u) && b v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c u <;> cases a u <;> cases b v <;> simp [bop]
        refine rectCover_sub (fun u v ht => ?_) (rectCover_rect (fun u => c u && a u) b h1)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq] at ht
        revert ht; cases c u <;> cases a u <;> cases b v <;> simp [bop]
    · cases op0
      · have h1 : LeFn (fun _ v => c v && b v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c v <;> cases b v <;> simp [bop]
        have h2 : LeFn (fun u v => a u && c v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c v <;> cases a u <;> simp [bop]
        have hu := rectCover_or (rectCover_stripe hR hC (Or.inr ⟨fun v => c v && b v, fun _ _ => rfl⟩) h1)
          (rectCover_rect a c h2)
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq] at ht
        revert ht; cases c v <;> cases a u <;> cases b v <;> simp [bop]
      · have h1 : LeFn (fun u v => a u && (c v && b v)) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq]
          revert ht; cases c v <;> cases a u <;> cases b v <;> simp [bop]
        refine rectCover_sub (fun u v ht => ?_) (rectCover_rect a (fun v => c v && b v) h1)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq] at ht
        revert ht; cases c v <;> cases a u <;> cases b v <;> simp [bop]

lemma rc_gate2 {M f : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hf : IsGate2 f) (hle : LeFn f M) : RectCover M f 1 := by
  rcases hf with h1 | ⟨op, s, g, hs, hg, heq⟩
  · exact rc_gate1 hR hC h1 hle
  · have hle' : LeFn (fun u v => bop op (s u v) (g u v)) M := fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); rw [heq]; simpa [bop] using ht)
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq] at ht; simpa [bop] using ht) (rc_stripe_gate1 hR hC op hs hg hle')

lemma rc_gate1_inter_gate1 {M f g : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hf : IsGate1 f) (hg : IsGate1 g) (hle : LeFn (fun u v => f u v && g u v) M) :
    RectCover M (fun u v => f u v && g u v) 2 := by
  obtain ⟨op1, a1, b1, heq1⟩ := hf
  cases op1
  · obtain ⟨op2, a2, b2, heq2⟩ := hg
    cases op2
    · have hr : LeFn (fun u _ => a1 u && a2 u) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq1, heq2]
        revert ht; cases a1 u <;> cases a2 u <;> simp [bop]
      have hc : LeFn (fun _ v => b1 v && b2 v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq1, heq2]
        revert ht; cases b1 v <;> cases b2 v <;> simp [bop]
      have h1 : LeFn (fun u v => a1 u && b2 v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq1, heq2]
        revert ht; cases a1 u <;> cases b2 v <;> simp [bop]
      have h2 : LeFn (fun u v => a2 u && b1 v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq1, heq2]
        revert ht; cases a2 u <;> cases b1 v <;> simp [bop]
      have hu1 := rectCover_or (rectCover_stripe hR hC (Or.inl ⟨fun u => a1 u && a2 u, fun _ _ => rfl⟩) hr)
        (rectCover_stripe hR hC (Or.inr ⟨fun v => b1 v && b2 v, fun _ _ => rfl⟩) hc)
      have hu2 := rectCover_or (rectCover_rect a1 b2 h1) (rectCover_rect a2 b1 h2)
      have hu := rectCover_or hu1 hu2
      refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
      (try dsimp only at ht); (try dsimp only); rw [heq1, heq2] at ht
      revert ht; cases a1 u <;> cases b1 v <;> cases a2 u <;> cases b2 v <;> simp [bop]
    · have hle' : LeFn (fun u v => (a2 u && b2 v) && f u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq2]
        revert ht; cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
      have hrc := rc_rect_inter_gate1 a2 b2 ⟨false, a1, b1, heq1⟩ hle'
      refine rectCover_sub (fun u v ht => ?_) hrc
      (try dsimp only at ht); (try dsimp only); rw [heq2] at ht
      revert ht; cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
  · have hle' : LeFn (fun u v => (a1 u && b1 v) && g u v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
      revert ht; cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]
    have hrc := rc_rect_inter_gate1 a1 b1 hg hle'
    refine rectCover_sub (fun u v ht => ?_) hrc
    (try dsimp only at ht); (try dsimp only); rw [heq1] at ht
    revert ht; cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]

lemma rc_stripe_gate1_gate1 {M S f g : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hS : IsStripe S) (hf : IsGate1 f) (hg : IsGate1 g)
    (hle : LeFn (fun u v => S u v && (f u v && g u v)) M) :
    RectCover M (fun u v => S u v && (f u v && g u v)) 3 := by
  obtain ⟨op1, a1, b1, heq1⟩ := hf
  obtain ⟨op2, a2, b2, heq2⟩ := hg
  cases op1
  · cases op2
    · rcases hS with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hr : LeFn (fun u _ => c u && a1 u && a2 u) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c u <;> cases a1 u <;> cases a2 u <;> simp [bop]
        have h1 : LeFn (fun u v => c u && (b1 v && b2 v)) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c u <;> cases b1 v <;> cases b2 v <;> simp [bop]
        have h2 : LeFn (fun u v => (c u && a1 u) && b2 v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c u <;> cases a1 u <;> cases b2 v <;> simp [bop]
        have h3 : LeFn (fun u v => (c u && a2 u) && b1 v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c u <;> cases a2 u <;> cases b1 v <;> simp [bop]
        have hu := rectCover_or
          (rectCover_or (rectCover_stripe hR hC (Or.inl ⟨fun u => c u && a1 u && a2 u, fun _ _ => rfl⟩) hr)
            (rectCover_rect c (fun v => b1 v && b2 v) h1))
          (rectCover_or (rectCover_rect (fun u => c u && a1 u) b2 h2)
            (rectCover_rect (fun u => c u && a2 u) b1 h3))
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2] at ht
        revert ht; cases c u <;> cases a1 u <;> cases b1 v <;> cases a2 u <;> cases b2 v <;> simp [bop]
      · have hcol : LeFn (fun _ v => c v && b1 v && b2 v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c v <;> cases b1 v <;> cases b2 v <;> simp [bop]
        have h1 : LeFn (fun u v => (a1 u && a2 u) && c v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c v <;> cases a1 u <;> cases a2 u <;> simp [bop]
        have h2 : LeFn (fun u v => a1 u && (c v && b2 v)) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c v <;> cases a1 u <;> cases b2 v <;> simp [bop]
        have h3 : LeFn (fun u v => a2 u && (c v && b1 v)) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2]
          revert ht; cases c v <;> cases a2 u <;> cases b1 v <;> simp [bop]
        have hu := rectCover_or
          (rectCover_or (rectCover_stripe hR hC (Or.inr ⟨fun v => c v && b1 v && b2 v, fun _ _ => rfl⟩) hcol)
            (rectCover_rect (fun u => a1 u && a2 u) c h1))
          (rectCover_or (rectCover_rect a1 (fun v => c v && b2 v) h2)
            (rectCover_rect a2 (fun v => c v && b1 v) h3))
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
        (try dsimp only at ht); (try dsimp only); rw [hc, heq1, heq2] at ht
        revert ht; cases c v <;> cases a1 u <;> cases b1 v <;> cases a2 u <;> cases b2 v <;> simp [bop]
    · rcases hS with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hle' : LeFn (fun u v => ((c u && a2 u) && b2 v) && f u v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq2]
          revert ht; cases c u <;> cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_rect_inter_gate1 (fun u => c u && a2 u) b2 ⟨false, a1, b1, heq1⟩ hle'))
        (try dsimp only at ht); (try dsimp only); rw [hc, heq2] at ht
        revert ht; cases c u <;> cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
      · have hle' : LeFn (fun u v => (a2 u && (c v && b2 v)) && f u v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq2]
          revert ht; cases c v <;> cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_rect_inter_gate1 a2 (fun v => c v && b2 v) ⟨false, a1, b1, heq1⟩ hle'))
        (try dsimp only at ht); (try dsimp only); rw [hc, heq2] at ht
        revert ht; cases c v <;> cases a2 u <;> cases b2 v <;> cases f u v <;> simp [bop]
  · rcases hS with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hle' : LeFn (fun u v => ((c u && a1 u) && b1 v) && g u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1]
        revert ht; cases c u <;> cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]
      refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
        (rc_rect_inter_gate1 (fun u => c u && a1 u) b1 ⟨op2, a2, b2, heq2⟩ hle'))
      (try dsimp only at ht); (try dsimp only); rw [hc, heq1] at ht
      revert ht; cases c u <;> cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]
    · have hle' : LeFn (fun u v => (a1 u && (c v && b1 v)) && g u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hc, heq1]
        revert ht; cases c v <;> cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]
      refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
        (rc_rect_inter_gate1 a1 (fun v => c v && b1 v) ⟨op2, a2, b2, heq2⟩ hle'))
      (try dsimp only at ht); (try dsimp only); rw [hc, heq1] at ht
      revert ht; cases c v <;> cases a1 u <;> cases b1 v <;> cases g u v <;> simp [bop]

lemma rc_stripe_inter_gate2 {M S f : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hS : IsStripe S) (hf : IsGate2 f) (hle : LeFn (fun u v => S u v && f u v) M) :
    RectCover M (fun u v => S u v && f u v) 2 := by
  rcases hf with h1 | ⟨op, S1, g, hS1, hg, heq⟩
  · exact rectCover_mono (by omega) (rc_stripe_gate1 hR hC true hS h1 hle)
  · cases op
    · have h1 : LeFn (fun u v => bop true (S u v) (S1 u v)) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases S u v <;> cases S1 u v <;> simp [bop]
      have h2 : LeFn (fun u v => bop true (S u v) (g u v)) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases S u v <;> cases g u v <;> simp [bop]
      have hu := rectCover_or (rc_gate1 hR hC (isGate1_of_bop_stripes true hS hS1) h1)
        (rc_stripe_gate1 hR hC true hS hg h2)
      refine rectCover_sub (fun u v ht => ?_) hu
      (try dsimp only at ht); (try dsimp only); rw [heq] at ht
      revert ht; cases S u v <;> cases S1 u v <;> cases g u v <;> simp [bop]
    · have hle' : LeFn (fun u v => (S u v && S1 u v) && g u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases S u v <;> cases S1 u v <;> cases g u v <;> simp [bop]
      rcases hS with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rcases hS1 with ⟨a1, ha1⟩ | ⟨b1, hb1⟩
      · have hst : IsStripe (fun u v => S u v && S1 u v) :=
          Or.inl ⟨fun u => a u && a1 u, fun u v => by dsimp only; rw [ha, ha1]⟩
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_stripe_gate1 hR hC true hst hg hle'))
        (try dsimp only at ht); (try dsimp only); rw [heq] at ht; revert ht; cases S u v <;> cases S1 u v <;> cases g u v <;> simp [bop]
      · have hle'' : LeFn (fun u v => (a u && b1 v) && g u v) M := by
          intro u v ht; apply hle' u v; (try dsimp only at ht); (try dsimp only); rw [ha, hb1]; exact ht
        refine rectCover_sub (fun u v ht => ?_) (rc_rect_inter_gate1 a b1 hg hle'')
        (try dsimp only at ht); (try dsimp only); rw [heq, ha, hb1] at ht; revert ht; cases a u <;> cases b1 v <;> cases g u v <;> simp [bop]
      · have hle'' : LeFn (fun u v => (a1 u && b v) && g u v) M := by
          intro u v ht; apply hle' u v; (try dsimp only at ht); (try dsimp only); rw [hb, ha1]
          revert ht; cases a1 u <;> cases b v <;> cases g u v <;> simp
        refine rectCover_sub (fun u v ht => ?_) (rc_rect_inter_gate1 a1 b hg hle'')
        (try dsimp only at ht); (try dsimp only); rw [heq, hb, ha1] at ht; revert ht; cases a1 u <;> cases b v <;> cases g u v <;> simp [bop]
      · have hst : IsStripe (fun u v => S u v && S1 u v) :=
          Or.inr ⟨fun v => b v && b1 v, fun u v => by dsimp only; rw [hb, hb1]⟩
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_stripe_gate1 hR hC true hst hg hle'))
        (try dsimp only at ht); (try dsimp only); rw [heq] at ht; revert ht; cases S u v <;> cases S1 u v <;> cases g u v <;> simp [bop]

lemma rc_rect_inter_gate2 {M f : Fin 5 → Fin 5 → Bool} (a b : Fin 5 → Bool)
    (hf : IsGate2 f) (hle : LeFn (fun u v => (a u && b v) && f u v) M) :
    RectCover M (fun u v => (a u && b v) && f u v) 3 := by
  rcases hf with h1 | ⟨op, S1, g, hS1, hg, heq⟩
  · exact rectCover_mono (by omega) (rc_rect_inter_gate1 a b h1 hle)
  · cases op
    · have h1 : LeFn (fun u v => (a u && b v) && S1 u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases a u <;> cases b v <;> cases S1 u v <;> simp [bop]
      have h2 : LeFn (fun u v => (a u && b v) && g u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases a u <;> cases b v <;> cases g u v <;> simp [bop]
      have hrc1 : RectCover M (fun u v => (a u && b v) && S1 u v) 1 := by
        rcases hS1 with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine rectCover_sub (fun u v ht => ?_)
            (rectCover_rect (fun u => a u && c u) b (fun u v ht => by
              apply h1 u v; (try dsimp only at ht); (try dsimp only); rw [hc]; revert ht; cases a u <;> cases b v <;> cases c u <;> simp))
          (try dsimp only at ht); (try dsimp only); rw [hc] at ht; revert ht; cases a u <;> cases b v <;> cases c u <;> simp
        · refine rectCover_sub (fun u v ht => ?_)
            (rectCover_rect a (fun v => b v && c v) (fun u v ht => by
              apply h1 u v; (try dsimp only at ht); (try dsimp only); rw [hc]; revert ht; cases a u <;> cases b v <;> cases c v <;> simp))
          (try dsimp only at ht); (try dsimp only); rw [hc] at ht; revert ht; cases a u <;> cases b v <;> cases c v <;> simp
      have hu := rectCover_or hrc1 (rc_rect_inter_gate1 a b hg h2)
      refine rectCover_sub (fun u v ht => ?_) hu
      (try dsimp only at ht); (try dsimp only); rw [heq] at ht; revert ht; cases a u <;> cases b v <;> cases S1 u v <;> cases g u v <;> simp [bop]
    · rcases hS1 with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hle' : LeFn (fun u v => ((a u && c u) && b v) && g u v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq, hc]
          revert ht; cases a u <;> cases b v <;> cases c u <;> cases g u v <;> simp [bop]
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_rect_inter_gate1 (fun u => a u && c u) b hg hle'))
        (try dsimp only at ht); (try dsimp only); rw [heq, hc] at ht; revert ht; cases a u <;> cases b v <;> cases c u <;> cases g u v <;> simp [bop]
      · have hle' : LeFn (fun u v => (a u && (b v && c v)) && g u v) M := by
          intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq, hc]
          revert ht; cases a u <;> cases b v <;> cases c v <;> cases g u v <;> simp [bop]
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_rect_inter_gate1 a (fun v => b v && c v) hg hle'))
        (try dsimp only at ht); (try dsimp only); rw [heq, hc] at ht; revert ht; cases a u <;> cases b v <;> cases c v <;> cases g u v <;> simp [bop]

lemma rc_gate1_inter_gate2 {M f g : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hf : IsGate1 f) (hg : IsGate2 g) (hle : LeFn (fun u v => f u v && g u v) M) :
    RectCover M (fun u v => f u v && g u v) 3 := by
  rcases hg with h1 | ⟨op, S1, h, hS1, hh, heq⟩
  · exact rectCover_mono (by omega) (rc_gate1_inter_gate1 hR hC hf h1 hle)
  · cases op
    · have h1 : LeFn (fun u v => bop true (S1 u v) (f u v)) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases f u v <;> cases S1 u v <;> simp [bop]
      have h2 : LeFn (fun u v => f u v && h u v) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases f u v <;> cases h u v <;> simp [bop]
      have hu := rectCover_or (rc_stripe_gate1 hR hC true hS1 hf h1)
        (rc_gate1_inter_gate1 hR hC hf hh h2)
      refine rectCover_sub (fun u v ht => ?_) hu
      (try dsimp only at ht); (try dsimp only); rw [heq] at ht; revert ht; cases f u v <;> cases S1 u v <;> cases h u v <;> simp [bop]
    · have hle' : LeFn (fun u v => S1 u v && (f u v && h u v)) M := by
        intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq]
        revert ht; cases f u v <;> cases S1 u v <;> cases h u v <;> simp [bop]
      refine rectCover_sub (fun u v ht => ?_) (rc_stripe_gate1_gate1 hR hC hS1 hf hh hle')
      (try dsimp only at ht); (try dsimp only); rw [heq] at ht; revert ht; cases f u v <;> cases S1 u v <;> cases h u v <;> simp [bop]

lemma rc_two_stripes_inter_gate2 {M S1 S2 f : Fin 5 → Fin 5 → Bool}
    (hR : NoFullRow M) (hC : NoFullCol M)
    (hS1 : IsStripe S1) (hS2 : IsStripe S2) (hf : IsGate2 f)
    (hle : LeFn (fun u v => (S1 u v && S2 u v) && f u v) M) :
    RectCover M (fun u v => (S1 u v && S2 u v) && f u v) 3 := by
  rcases hS1 with ⟨a1, ha1⟩ | ⟨b1, hb1⟩ <;> rcases hS2 with ⟨a2, ha2⟩ | ⟨b2, hb2⟩
  · have hst : IsStripe (fun u v => S1 u v && S2 u v) :=
      Or.inl ⟨fun u => a1 u && a2 u, fun u v => by dsimp only; rw [ha1, ha2]⟩
    exact rectCover_mono (by omega) (rc_stripe_inter_gate2 hR hC hst hf hle)
  · have hle' : LeFn (fun u v => (a1 u && b2 v) && f u v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [ha1, hb2]; exact ht
    refine rectCover_sub (fun u v ht => ?_) (rc_rect_inter_gate2 a1 b2 hf hle')
    (try dsimp only at ht); (try dsimp only); rw [ha1, hb2] at ht; exact ht
  · have hle' : LeFn (fun u v => (a2 u && b1 v) && f u v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [hb1, ha2]
      revert ht; cases a2 u <;> cases b1 v <;> cases f u v <;> simp
    refine rectCover_sub (fun u v ht => ?_) (rc_rect_inter_gate2 a2 b1 hf hle')
    (try dsimp only at ht); (try dsimp only); rw [hb1, ha2] at ht; revert ht; cases a2 u <;> cases b1 v <;> cases f u v <;> simp
  · have hst : IsStripe (fun u v => S1 u v && S2 u v) :=
      Or.inr ⟨fun v => b1 v && b2 v, fun u v => by dsimp only; rw [hb1, hb2]⟩
    exact rectCover_mono (by omega) (rc_stripe_inter_gate2 hR hC hst hf hle)

lemma prog_gate0_isGate1 {k : Nat} (P : Prog k) (hk : 0 < k) : IsGate1 (val P 0) := by
  have hwf := P.wf ⟨0, hk⟩
  have heq : ∀ u v, val P 0 u v =
      bop (P.op ⟨0, hk⟩) (evalSrc (val P) (P.s1 ⟨0, hk⟩) u v) (evalSrc (val P) (P.s2 ⟨0, hk⟩) u v) :=
    val_eq P ⟨0, hk⟩
  have hst : ∀ s : Src, srcLt 0 s → IsStripe (evalSrc (val P) s) := by
    intro s hs
    cases s with
    | row a => exact Or.inl ⟨a, fun _ _ => rfl⟩
    | col b => exact Or.inr ⟨b, fun _ _ => rfl⟩
    | prev j => exact False.elim (Nat.not_lt_zero j hs)
  have h1 := isGate1_of_bop_stripes (P.op ⟨0, hk⟩) (hst _ hwf.1) (hst _ hwf.2)
  obtain ⟨op, a, b, h1eq⟩ := h1
  exact ⟨op, a, b, fun u v => (heq u v).trans (h1eq u v)⟩

lemma prog_gate1_form {k : Nat} (P : Prog k) (hk : 1 < k) :
    IsGate1 (val P 1) ∨
      ∃ (op : Bool) (s : Fin 5 → Fin 5 → Bool),
        IsStripe s ∧ ∀ u v, val P 1 u v = bop op (s u v) (val P 0 u v) := by
  have h0 := prog_gate0_isGate1 P (by omega)
  have hwf := P.wf ⟨1, hk⟩
  have heq : ∀ u v, val P 1 u v =
      bop (P.op ⟨1, hk⟩) (evalSrc (val P) (P.s1 ⟨1, hk⟩) u v) (evalSrc (val P) (P.s2 ⟨1, hk⟩) u v) :=
    val_eq P ⟨1, hk⟩
  cases hs1 : P.s1 ⟨1, hk⟩ <;> cases hs2 : P.s2 ⟨1, hk⟩
  · rename_i a1 a2; left
    have h1 := isGate1_of_bop_stripes (P.op ⟨1, hk⟩)
      (Or.inl ⟨a1, fun _ _ => rfl⟩) (Or.inl ⟨a2, fun _ _ => rfl⟩)
    obtain ⟨op, a, b, h1eq⟩ := h1
    exact ⟨op, a, b, fun u v => by rw [heq, hs1, hs2]; exact h1eq u v⟩
  · rename_i a1 b2; left
    have h1 := isGate1_of_bop_stripes (P.op ⟨1, hk⟩)
      (Or.inl ⟨a1, fun _ _ => rfl⟩) (Or.inr ⟨b2, fun _ _ => rfl⟩)
    obtain ⟨op, a, b, h1eq⟩ := h1
    exact ⟨op, a, b, fun u v => by rw [heq, hs1, hs2]; exact h1eq u v⟩
  · rename_i a j
    have hj : j = 0 := by have := hwf.2; rw [hs2] at this; exact Nat.lt_one_iff.mp this
    subst hj
    right
    exact ⟨P.op ⟨1, hk⟩, fun u _ => a u, Or.inl ⟨a, fun _ _ => rfl⟩,
      fun u v => by rw [heq, hs1, hs2]; rfl⟩
  · rename_i b1 a2; left
    have h1 := isGate1_of_bop_stripes (P.op ⟨1, hk⟩)
      (Or.inr ⟨b1, fun _ _ => rfl⟩) (Or.inl ⟨a2, fun _ _ => rfl⟩)
    obtain ⟨op, a, b, h1eq⟩ := h1
    exact ⟨op, a, b, fun u v => by rw [heq, hs1, hs2]; exact h1eq u v⟩
  · rename_i b1 b2; left
    have h1 := isGate1_of_bop_stripes (P.op ⟨1, hk⟩)
      (Or.inr ⟨b1, fun _ _ => rfl⟩) (Or.inr ⟨b2, fun _ _ => rfl⟩)
    obtain ⟨op, a, b, h1eq⟩ := h1
    exact ⟨op, a, b, fun u v => by rw [heq, hs1, hs2]; exact h1eq u v⟩
  · rename_i b j
    have hj : j = 0 := by have := hwf.2; rw [hs2] at this; exact Nat.lt_one_iff.mp this
    subst hj
    right
    exact ⟨P.op ⟨1, hk⟩, fun _ v => b v, Or.inr ⟨b, fun _ _ => rfl⟩,
      fun u v => by rw [heq, hs1, hs2]; rfl⟩
  · rename_i j a
    have hj : j = 0 := by have := hwf.1; rw [hs1] at this; exact Nat.lt_one_iff.mp this
    subst hj
    right
    refine ⟨P.op ⟨1, hk⟩, fun u _ => a u, Or.inl ⟨a, fun _ _ => rfl⟩, fun u v => ?_⟩
    rw [heq, hs1, hs2]; cases P.op ⟨1, hk⟩ <;> simp [evalSrc, bop, Bool.and_comm, Bool.or_comm]
  · rename_i j b
    have hj : j = 0 := by have := hwf.1; rw [hs1] at this; exact Nat.lt_one_iff.mp this
    subst hj
    right
    refine ⟨P.op ⟨1, hk⟩, fun _ v => b v, Or.inr ⟨b, fun _ _ => rfl⟩, fun u v => ?_⟩
    rw [heq, hs1, hs2]; cases P.op ⟨1, hk⟩ <;> simp [evalSrc, bop, Bool.and_comm, Bool.or_comm]
  · rename_i j1 j2
    have hj1 : j1 = 0 := by have := hwf.1; rw [hs1] at this; exact Nat.lt_one_iff.mp this
    have hj2 : j2 = 0 := by have := hwf.2; rw [hs2] at this; exact Nat.lt_one_iff.mp this
    subst hj1; subst hj2
    left
    obtain ⟨op, a, b, h0eq⟩ := h0
    refine ⟨op, a, b, fun u v => ?_⟩
    rw [heq, hs1, hs2, ← h0eq]
    simp only [evalSrc]
    cases P.op ⟨1, hk⟩ <;> cases val P 0 u v <;> rfl

lemma prog_gate1_isGate2 {k : Nat} (P : Prog k) (hk : 1 < k) : IsGate2 (val P 1) := by
  rcases prog_gate1_form P hk with h1 | ⟨op, s, hs, heq⟩
  · exact Or.inl h1
  · exact Or.inr ⟨op, s, val P 0, hs, prog_gate0_isGate1 P (by omega), heq⟩

lemma src_le2_isGate2 {k : Nat} (P : Prog k) (hk : 2 ≤ k) (s : Src) (hs : srcLt 2 s) :
    IsGate2 (evalSrc (val P) s) := by
  cases s with
  | row a => exact Or.inl (isGate1_of_stripe (Or.inl ⟨a, fun _ _ => rfl⟩))
  | col b => exact Or.inl (isGate1_of_stripe (Or.inr ⟨b, fun _ _ => rfl⟩))
  | prev j =>
    have hj : j = 0 ∨ j = 1 := by have : j < 2 := hs; omega
    rcases hj with rfl | rfl
    · exact Or.inl (prog_gate0_isGate1 P (by omega))
    · exact prog_gate1_isGate2 P (by omega)

lemma rc_pair_le2_inter {k : Nat} (P : Prog k) (hk : 2 ≤ k)
    {M : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (s1 s2 : Src) (hs1 : srcLt 2 s1) (hs2 : srcLt 2 s2)
    (hle : LeFn (fun u v => evalSrc (val P) s1 u v && evalSrc (val P) s2 u v) M) :
    RectCover M (fun u v => evalSrc (val P) s1 u v && evalSrc (val P) s2 u v) 2 := by
  have h01 : ∀ (g1 g2 : Fin 5 → Fin 5 → Bool),
      (∀ u v, g1 u v = val P 0 u v) → (∀ u v, g2 u v = val P 1 u v) →
      LeFn (fun u v => g1 u v && g2 u v) M →
      RectCover M (fun u v => g1 u v && g2 u v) 2 := by
    intro g1 g2 hg1 hg2 hle01
    have hle' : LeFn (fun u v => val P 0 u v && val P 1 u v) M := fun u v ht =>
      hle01 u v (by (try dsimp only at ht); (try dsimp only); rw [hg1, hg2]; exact ht)
    have hrc : RectCover M (fun u v => val P 0 u v && val P 1 u v) 2 := by
      rcases prog_gate1_form P (by omega) with h1 | ⟨op1, S1, hS1, heq1⟩
      · exact rc_gate1_inter_gate1 hR hC (prog_gate0_isGate1 P (by omega)) h1 hle'
      · cases op1
        · have hle0 : LeFn (val P 0) M := by
            intro u v ht; apply hle' u v; dsimp only; rw [heq1, ht]; simp [bop]
          refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
            (rc_gate1 hR hC (prog_gate0_isGate1 P (by omega)) hle0))
          exact (Bool.and_eq_true _ _).mp ht |>.1
        · have hle1 : LeFn (fun u v => bop true (S1 u v) (val P 0 u v)) M := by
            intro u v ht; apply hle' u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
            revert ht; cases S1 u v <;> cases val P 0 u v <;> simp [bop]
          refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
            (rc_stripe_gate1 hR hC true hS1 (prog_gate0_isGate1 P (by omega)) hle1))
          (try dsimp only at ht); (try dsimp only); rw [heq1] at ht; revert ht; cases S1 u v <;> cases val P 0 u v <;> simp [bop]
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [← hg1, ← hg2]; exact ht) hrc
  cases s1 with
  | row a =>
    exact rc_stripe_inter_gate2 hR hC (Or.inl ⟨a, fun _ _ => rfl⟩) (src_le2_isGate2 P hk s2 hs2) hle
  | col b =>
    exact rc_stripe_inter_gate2 hR hC (Or.inr ⟨b, fun _ _ => rfl⟩) (src_le2_isGate2 P hk s2 hs2) hle
  | prev j1 =>
    have hj1 : j1 = 0 ∨ j1 = 1 := by have : j1 < 2 := hs1; omega
    cases s2 with
    | row a =>
      have hle' : LeFn (fun u v => a u && evalSrc (val P) (.prev j1) u v) M := fun u v ht =>
        hle u v (by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
      refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
        (rc_stripe_inter_gate2 hR hC (Or.inl ⟨a, fun _ _ => rfl⟩) (src_le2_isGate2 P hk (.prev j1) hs1) hle')
    | col b =>
      have hle' : LeFn (fun u v => b v && evalSrc (val P) (.prev j1) u v) M := fun u v ht =>
        hle u v (by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
      refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
        (rc_stripe_inter_gate2 hR hC (Or.inr ⟨b, fun _ _ => rfl⟩) (src_le2_isGate2 P hk (.prev j1) hs1) hle')
    | prev j2 =>
      have hj2 : j2 = 0 ∨ j2 = 1 := by have : j2 < 2 := hs2; omega
      rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · have hle0 : LeFn (val P 0) M := fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); simp [evalSrc, ht])
        exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => (Bool.and_eq_true _ _).mp ht |>.1)
          (rc_gate1 hR hC (prog_gate0_isGate1 P (by omega)) hle0))
      · exact h01 (val P 0) (val P 1) (fun _ _ => rfl) (fun _ _ => rfl) hle
      · have hle' : LeFn (fun u v => val P 0 u v && val P 1 u v) M := fun u v ht =>
          hle u v (by (try dsimp only at ht); (try dsimp only); simp only [evalSrc]; rw [Bool.and_comm]; exact ht)
        exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht; rw [Bool.and_comm]; exact ht)
          (h01 (val P 0) (val P 1) (fun _ _ => rfl) (fun _ _ => rfl) hle')
      · have hle1 : LeFn (val P 1) M := fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); simp [evalSrc, ht])
        exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => (Bool.and_eq_true _ _).mp ht |>.1)
          (rc_gate2 hR hC (prog_gate1_isGate2 P (by omega)) hle1))

lemma rc_prog_le2 {k : Nat} (P : Prog k) {M : Fin 5 → Fin 5 → Bool}
    (hR : NoFullRow M) (hC : NoFullCol M) (j : Nat) (hj : j < k) (hj2 : j < 2)
    (hle : LeFn (val P j) M) : RectCover M (val P j) 1 := by
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · exact rc_gate1 hR hC (prog_gate0_isGate1 P hj) hle
  · exact rc_gate2 hR hC (prog_gate1_isGate2 P hj) hle

lemma rc_prog_gate2 {k : Nat} (P : Prog k) (hk : 2 < k) {M : Fin 5 → Fin 5 → Bool}
    (hR : NoFullRow M) (hC : NoFullCol M) (hle : LeFn (val P 2) M) :
    RectCover M (val P 2) 2 := by
  have hwf := P.wf ⟨2, hk⟩
  have heq : ∀ u v, val P 2 u v =
      bop (P.op ⟨2, hk⟩) (evalSrc (val P) (P.s1 ⟨2, hk⟩) u v) (evalSrc (val P) (P.s2 ⟨2, hk⟩) u v) :=
    val_eq P ⟨2, hk⟩
  cases ho : P.op ⟨2, hk⟩
  · have h1 : LeFn (evalSrc (val P) (P.s1 ⟨2, hk⟩)) M := fun u v ht =>
      hle u v (by rw [heq, ho]; simp [bop, ht])
    have h2 : LeFn (evalSrc (val P) (P.s2 ⟨2, hk⟩)) M := fun u v ht =>
      hle u v (by rw [heq, ho]; simp [bop, ht])
    have hu := rectCover_or (rc_gate2 hR hC (src_le2_isGate2 P (by omega) _ hwf.1) h1)
      (rc_gate2 hR hC (src_le2_isGate2 P (by omega) _ hwf.2) h2)
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht) hu
  · have hle' : LeFn (fun u v => evalSrc (val P) (P.s1 ⟨2, hk⟩) u v && evalSrc (val P) (P.s2 ⟨2, hk⟩) u v) M :=
      fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); rw [heq, ho]; simpa [bop] using ht)
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht)
      (rc_pair_le2_inter P (by omega) hR hC _ _ hwf.1 hwf.2 hle')

lemma rc_stripe_inter_gate2_val {k : Nat} (P : Prog k) (hk : 2 < k)
    {M S : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hS : IsStripe S) (hle : LeFn (fun u v => S u v && val P 2 u v) M) :
    RectCover M (fun u v => S u v && val P 2 u v) 3 := by
  have hwf := P.wf ⟨2, hk⟩
  have heq := val_eq P ⟨2, hk⟩
  cases ho : P.op ⟨2, hk⟩
  · have h1 : LeFn (fun u v => S u v && evalSrc (val P) (P.s1 ⟨2, hk⟩) u v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq, ho]
      revert ht; cases S u v <;> cases evalSrc (val P) (P.s1 ⟨2, hk⟩) u v <;> simp [bop]
    have h2 : LeFn (fun u v => S u v && evalSrc (val P) (P.s2 ⟨2, hk⟩) u v) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq, ho]
      revert ht; cases S u v <;> cases evalSrc (val P) (P.s2 ⟨2, hk⟩) u v <;> simp [bop]
    have hsrc1_or_g1 : ∀ s1 s2 : Src, srcLt 2 s1 → srcLt 2 s2 →
        LeFn (fun u v => S u v && evalSrc (val P) s1 u v) M →
        LeFn (fun u v => S u v && evalSrc (val P) s2 u v) M →
        RectCover M (fun u v => (S u v && evalSrc (val P) s1 u v) || (S u v && evalSrc (val P) s2 u v)) 3 := by
      intro s1 s2 hs1 hs2 hl1 hl2
      have isG1_if_not1 : ∀ s : Src, srcLt 2 s → s ≠ .prev 1 → IsGate1 (evalSrc (val P) s) := by
        intro s hs hne
        cases s with
        | row a => exact isGate1_of_stripe (Or.inl ⟨a, fun _ _ => rfl⟩)
        | col b => exact isGate1_of_stripe (Or.inr ⟨b, fun _ _ => rfl⟩)
        | prev j =>
          have hj : j = 0 := by have : j < 2 := hs; have : j ≠ 1 := fun h => hne (by rw [h]); omega
          subst hj; exact prog_gate0_isGate1 P (by omega)
      by_cases h11 : s1 = .prev 1
      · by_cases h21 : s2 = .prev 1
        · subst h11; subst h21
          refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
            (rc_stripe_inter_gate2 hR hC hS (prog_gate1_isGate2 P (by omega)) hl1))
          (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 1 u v <;> simp
        · exact rectCover_or (rc_stripe_inter_gate2 hR hC hS (src_le2_isGate2 P (by omega) s1 hs1) hl1)
            (rc_stripe_gate1 hR hC true hS (isG1_if_not1 s2 hs2 h21) hl2)
      · have hu := rectCover_or (rc_stripe_gate1 hR hC true hS (isG1_if_not1 s1 hs1 h11) hl1)
          (rc_stripe_inter_gate2 hR hC hS (src_le2_isGate2 P (by omega) s2 hs2) hl2)
        exact rectCover_mono (by omega) hu
    have hu := hsrc1_or_g1 _ _ hwf.1 hwf.2 h1 h2
    refine rectCover_sub (fun u v ht => ?_) hu
    (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht
    revert ht; cases S u v <;> cases evalSrc (val P) (P.s1 ⟨2, hk⟩) u v <;>
      cases evalSrc (val P) (P.s2 ⟨2, hk⟩) u v <;> simp [bop]
  · have hle' : LeFn (fun u v => S u v && (evalSrc (val P) (P.s1 ⟨2, hk⟩) u v && evalSrc (val P) (P.s2 ⟨2, hk⟩) u v)) M := by
      intro u v ht; apply hle u v; (try dsimp only at ht); (try dsimp only); rw [heq, ho]; simpa [bop] using ht
    have htri : ∀ s1 s2 : Src, srcLt 2 s1 → srcLt 2 s2 →
        LeFn (fun u v => S u v && (evalSrc (val P) s1 u v && evalSrc (val P) s2 u v)) M →
        RectCover M (fun u v => S u v && (evalSrc (val P) s1 u v && evalSrc (val P) s2 u v)) 3 := by
      intro s1 s2 hs1 hs2 hlt
      cases s1 with
      | row a =>
        have hlt' : LeFn (fun u v => (S u v && a u) && evalSrc (val P) s2 u v) M := by
          intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
          simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases a u <;> cases evalSrc (val P) s2 u v <;> simp
        refine rectCover_sub (fun u v ht => ?_)
          (rc_two_stripes_inter_gate2 hR hC hS (Or.inl ⟨a, fun _ _ => rfl⟩) (src_le2_isGate2 P (by omega) s2 hs2) hlt')
        (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases a u <;> cases evalSrc (val P) s2 u v <;> simp
      | col b =>
        have hlt' : LeFn (fun u v => (S u v && b v) && evalSrc (val P) s2 u v) M := by
          intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
          simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases b v <;> cases evalSrc (val P) s2 u v <;> simp
        refine rectCover_sub (fun u v ht => ?_)
          (rc_two_stripes_inter_gate2 hR hC hS (Or.inr ⟨b, fun _ _ => rfl⟩) (src_le2_isGate2 P (by omega) s2 hs2) hlt')
        (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases b v <;> cases evalSrc (val P) s2 u v <;> simp
      | prev j1 =>
        cases s2 with
        | row a =>
          have hlt' : LeFn (fun u v => (S u v && a u) && val P j1 u v) M := by
            intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
            simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases a u <;> cases val P j1 u v <;> simp
          refine rectCover_sub (fun u v ht => ?_)
            (rc_two_stripes_inter_gate2 hR hC hS (Or.inl ⟨a, fun _ _ => rfl⟩) (src_le2_isGate2 P (by omega) (.prev j1) hs1) hlt')
          (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases a u <;> cases val P j1 u v <;> simp
        | col b =>
          have hlt' : LeFn (fun u v => (S u v && b v) && val P j1 u v) M := by
            intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
            simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases b v <;> cases val P j1 u v <;> simp
          refine rectCover_sub (fun u v ht => ?_)
            (rc_two_stripes_inter_gate2 hR hC hS (Or.inr ⟨b, fun _ _ => rfl⟩) (src_le2_isGate2 P (by omega) (.prev j1) hs1) hlt')
          (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases b v <;> cases val P j1 u v <;> simp
        | prev j2 =>
          have hj1 : j1 = 0 ∨ j1 = 1 := by have : j1 < 2 := hs1; omega
          have hj2 : j2 = 0 ∨ j2 = 1 := by have : j2 < 2 := hs2; omega
          rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
          · have hlt0 : LeFn (fun u v => S u v && val P 0 u v) M := fun u v ht =>
              hlt u v (by (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 0 u v <;> simp)
            refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
              (rc_stripe_gate1 hR hC true hS (prog_gate0_isGate1 P (by omega)) hlt0))
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
          · rcases prog_gate1_form P (by omega) with h1 | ⟨op1, S1, hS1, heq1⟩
            · exact rc_stripe_gate1_gate1 hR hC hS (prog_gate0_isGate1 P (by omega)) h1 hlt
            · cases op1
              · have hlt0 : LeFn (fun u v => S u v && val P 0 u v) M := by
                  intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); simp only [evalSrc]; rw [heq1]
                  revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
                refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
                  (rc_stripe_gate1 hR hC true hS (prog_gate0_isGate1 P (by omega)) hlt0))
                (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
              · have hlt' : LeFn (fun u v => (S u v && S1 u v) && val P 0 u v) M := by
                  intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); simp only [evalSrc]; rw [heq1]
                  revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
                refine rectCover_sub (fun u v ht => ?_)
                  (rc_two_stripes_inter_gate2 hR hC hS hS1 (Or.inl (prog_gate0_isGate1 P (by omega))) hlt')
                (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; rw [heq1] at ht
                revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
          · have hlt_sw : LeFn (fun u v => S u v && (val P 0 u v && val P 1 u v)) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢
              revert ht; cases S u v <;> cases val P 0 u v <;> cases val P 1 u v <;> simp
            have hrc : RectCover M (fun u v => S u v && (val P 0 u v && val P 1 u v)) 3 := by
              rcases prog_gate1_form P (by omega) with h1 | ⟨op1, S1, hS1, heq1⟩
              · exact rc_stripe_gate1_gate1 hR hC hS (prog_gate0_isGate1 P (by omega)) h1 hlt_sw
              · cases op1
                · have hlt0 : LeFn (fun u v => S u v && val P 0 u v) M := by
                    intro u v ht; apply hlt_sw u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
                  refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
                    (rc_stripe_gate1 hR hC true hS (prog_gate0_isGate1 P (by omega)) hlt0))
                  (try dsimp only at ht); (try dsimp only); revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
                · have hlt' : LeFn (fun u v => (S u v && S1 u v) && val P 0 u v) M := by
                    intro u v ht; apply hlt_sw u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
                  refine rectCover_sub (fun u v ht => ?_)
                    (rc_two_stripes_inter_gate2 hR hC hS hS1 (Or.inl (prog_gate0_isGate1 P (by omega))) hlt')
                  (try dsimp only at ht); (try dsimp only); rw [heq1] at ht; revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
            refine rectCover_sub (fun u v ht => ?_) hrc
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 0 u v <;> cases val P 1 u v <;> simp
          · have hlt1 : LeFn (fun u v => S u v && val P 1 u v) M := fun u v ht =>
              hlt u v (by (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 1 u v <;> simp)
            refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
              (rc_stripe_inter_gate2 hR hC hS (prog_gate1_isGate2 P (by omega)) hlt1))
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases S u v <;> cases val P 1 u v <;> simp
    exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht) (htri _ _ hwf.1 hwf.2 hle')

lemma rc_prev_inter_gate2_val {k : Nat} (P : Prog k) (hk : 2 < k)
    {M : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (a : Nat) (ha : a < 2) (hle : LeFn (fun u v => val P a u v && val P 2 u v) M) :
    RectCover M (fun u v => val P a u v && val P 2 u v) 3 := by
  have hwf := P.wf ⟨2, hk⟩
  have heq := val_eq P ⟨2, hk⟩
  have h_bop_with_prev : ∀ (op2 : Bool) (x y : Src), srcLt 2 x → srcLt 2 y →
      LeFn (fun u v => val P a u v && bop op2 (evalSrc (val P) x u v) (evalSrc (val P) y u v)) M →
      RectCover M (fun u v => val P a u v && bop op2 (evalSrc (val P) x u v) (evalSrc (val P) y u v)) 3 := by
    intro op2 x y hx hy hlt
    have habsorb : ∀ (z : Src), srcLt 2 z →
        (LeFn (fun u v => val P a u v && bop op2 (val P a u v) (evalSrc (val P) z u v)) M →
          RectCover M (fun u v => val P a u v && bop op2 (val P a u v) (evalSrc (val P) z u v)) 3) := by
      intro z hz hlz
      cases op2
      · have hle_a : LeFn (val P a) M := fun u v ht => hlz u v (by (try dsimp only at ht); (try dsimp only); simp [bop, ht])
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => (Bool.and_eq_true _ _).mp ht |>.1)
          (rc_prog_le2 P hR hC a (by omega) ha hle_a))
      · have hle_az : LeFn (fun u v => evalSrc (val P) (.prev a) u v && evalSrc (val P) z u v) M := by
          intro u v ht; apply hlz u v; (try dsimp only at ht); (try dsimp only)
          simp only [evalSrc, bop] at ht ⊢; revert ht; cases val P a u v <;> cases evalSrc (val P) z u v <;> simp
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_pair_le2_inter P (by omega) hR hC (.prev a) z ha hz hle_az))
        (try dsimp only at ht); (try dsimp only); simp only [evalSrc, bop] at ht ⊢; revert ht; cases val P a u v <;> cases evalSrc (val P) z u v <;> simp
    by_cases hxa : x = .prev a
    · subst hxa; exact habsorb y hy hlt
    · by_cases hya : y = .prev a
      · subst hya
        have hlt' : LeFn (fun u v => val P a u v && bop op2 (val P a u v) (evalSrc (val P) x u v)) M := by
          intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
          simp only [evalSrc, bop] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases evalSrc (val P) x u v <;> simp
        refine rectCover_sub (fun u v ht => ?_) (habsorb x hx hlt')
        (try dsimp only at ht); (try dsimp only); simp only [evalSrc, bop] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases evalSrc (val P) x u v <;> simp
      · have h_stripe_case : ∀ (S : Fin 5 → Fin 5 → Bool) (c : Nat),
            IsStripe S → c < 2 → c ≠ a →
            LeFn (fun u v => val P a u v && bop op2 (S u v) (val P c u v)) M →
            RectCover M (fun u v => val P a u v && bop op2 (S u v) (val P c u v)) 3 := by
          intro S c hS hc hca hlsc
          have hac_set : (a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0) := by omega
          cases op2
          · rcases prog_gate1_form P (by omega) with hg1 | ⟨op1, S1, hS1, heq1⟩
            · have ha_g1 : IsGate1 (val P a) := by
                rcases hac_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact prog_gate0_isGate1 P (by omega)
                · exact hg1
              have hc_g1 : IsGate1 (val P c) := by
                rcases hac_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hg1
                · exact prog_gate0_isGate1 P (by omega)
              have h1 : LeFn (fun u v => bop true (S u v) (val P a u v)) M := by
                intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only)
                revert ht; cases val P a u v <;> cases S u v <;> simp [bop]
              have h2 : LeFn (fun u v => val P a u v && val P c u v) M := by
                intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only)
                revert ht; cases val P a u v <;> cases val P c u v <;> simp [bop]
              have hu := rectCover_or (rc_stripe_gate1 hR hC true hS ha_g1 h1)
                (rc_gate1_inter_gate1 hR hC ha_g1 hc_g1 h2)
              refine rectCover_sub (fun u v ht => ?_) hu
              (try dsimp only at ht); (try dsimp only); revert ht; cases val P a u v <;> cases S u v <;> cases val P c u v <;> simp [bop]
            · rcases hac_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h1 : LeFn (fun u v => bop true (S u v) (val P 0 u v)) M := by
                  intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only)
                  revert ht; cases val P 0 u v <;> cases S u v <;> simp [bop]
                have h2 : LeFn (fun u v => evalSrc (val P) (.prev 0) u v && evalSrc (val P) (.prev 1) u v) M := by
                  intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only)
                  simp only [evalSrc, bop] at ht ⊢; revert ht; cases val P 0 u v <;> cases val P 1 u v <;> simp
                have hu := rectCover_or (rc_stripe_gate1 hR hC true hS (prog_gate0_isGate1 P (by omega)) h1)
                  (rc_pair_le2_inter P (by omega) hR hC (.prev 0) (.prev 1) (show 0 < 2 by omega) (show 1 < 2 by omega) h2)
                refine rectCover_sub (fun u v ht => ?_) hu
                (try dsimp only at ht); (try dsimp only); simp only [evalSrc, bop] at ht ⊢; revert ht; cases val P 0 u v <;> cases S u v <;> cases val P 1 u v <;> simp
              · cases op1
                · have h1 : LeFn (fun u v => bop true (S1 u v) (S u v)) M := by
                    intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases S1 u v <;> cases S u v <;> simp [bop]
                  have h2 : LeFn (val P 0) M := by
                    intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases val P 0 u v <;> simp [bop]
                  have hu := rectCover_or (rc_gate1 hR hC (isGate1_of_bop_stripes true hS1 hS) h1)
                    (rc_gate1 hR hC (prog_gate0_isGate1 P (by omega)) h2)
                  refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_) hu)
                  (try dsimp only at ht); (try dsimp only); simp only [bop] at ht ⊢; rw [heq1] at ht; revert ht; cases S1 u v <;> cases S u v <;> cases val P 0 u v <;> simp [bop]
                · have h1 : LeFn (val P 1) M := by
                    intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only); rw [heq1] at ht ⊢
                    revert ht; cases S1 u v <;> cases val P 0 u v <;> simp [bop]
                  refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
                    (rc_gate2 hR hC (prog_gate1_isGate2 P (by omega)) h1))
                  exact (Bool.and_eq_true _ _).mp ht |>.1
          · have hlt' : LeFn (fun u v => S u v && (val P 0 u v && val P 1 u v)) M := by
              intro u v ht; apply hlsc u v; (try dsimp only at ht); (try dsimp only)
              rcases hac_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (revert ht; cases S u v <;> cases val P 0 u v <;> cases val P 1 u v <;> simp [bop])
            have hrc : RectCover M (fun u v => S u v && (val P 0 u v && val P 1 u v)) 3 := by
              rcases prog_gate1_form P (by omega) with h1 | ⟨op1, S1, hS1, heq1⟩
              · exact rc_stripe_gate1_gate1 hR hC hS (prog_gate0_isGate1 P (by omega)) h1 hlt'
              · cases op1
                · have h0 : LeFn (fun u v => S u v && val P 0 u v) M := by
                    intro u v ht; apply hlt' u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
                  refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
                    (rc_stripe_gate1 hR hC true hS (prog_gate0_isGate1 P (by omega)) h0))
                  (try dsimp only at ht); (try dsimp only); revert ht; cases S u v <;> cases val P 0 u v <;> simp [bop]
                · have h0 : LeFn (fun u v => (S u v && S1 u v) && val P 0 u v) M := by
                    intro u v ht; apply hlt' u v; (try dsimp only at ht); (try dsimp only); rw [heq1]
                    revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
                  refine rectCover_sub (fun u v ht => ?_)
                    (rc_two_stripes_inter_gate2 hR hC hS hS1 (Or.inl (prog_gate0_isGate1 P (by omega))) h0)
                  (try dsimp only at ht); (try dsimp only); rw [heq1] at ht; revert ht; cases S u v <;> cases S1 u v <;> cases val P 0 u v <;> simp [bop]
            refine rectCover_sub (fun u v ht => ?_) hrc
            (try dsimp only at ht); (try dsimp only)
            rcases hac_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (revert ht; cases S u v <;> cases val P 0 u v <;> cases val P 1 u v <;> simp [bop])
        cases x with
        | row rx =>
          cases y with
          | row ry =>
            have hg1 := isGate1_of_bop_stripes op2 (Or.inl ⟨rx, fun _ _ => rfl⟩) (Or.inl ⟨ry, fun _ _ => rfl⟩)
            have hlt' : LeFn (fun u v => bop op2 (rx u) (ry u) && val P a u v) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht
            refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
              (rc_gate1_inter_gate2 hR hC hg1 (src_le2_isGate2 P (by omega) (.prev a) ha) hlt')
          | col cy =>
            have hg1 := isGate1_of_bop_stripes op2 (Or.inl ⟨rx, fun _ _ => rfl⟩) (Or.inr ⟨cy, fun _ _ => rfl⟩)
            have hlt' : LeFn (fun u v => bop op2 (rx u) (cy v) && val P a u v) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht
            refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
              (rc_gate1_inter_gate2 hR hC hg1 (src_le2_isGate2 P (by omega) (.prev a) ha) hlt')
          | prev c =>
            have hca : c ≠ a := fun h => hya (by rw [h])
            exact h_stripe_case (fun u _ => rx u) c (Or.inl ⟨rx, fun _ _ => rfl⟩) hy hca hlt
        | col cx =>
          cases y with
          | row ry =>
            have hg1 := isGate1_of_bop_stripes op2 (Or.inr ⟨cx, fun _ _ => rfl⟩) (Or.inl ⟨ry, fun _ _ => rfl⟩)
            have hlt' : LeFn (fun u v => bop op2 (cx v) (ry u) && val P a u v) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht
            refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
              (rc_gate1_inter_gate2 hR hC hg1 (src_le2_isGate2 P (by omega) (.prev a) ha) hlt')
          | col cy =>
            have hg1 := isGate1_of_bop_stripes op2 (Or.inr ⟨cx, fun _ _ => rfl⟩) (Or.inr ⟨cy, fun _ _ => rfl⟩)
            have hlt' : LeFn (fun u v => bop op2 (cx v) (cy v) && val P a u v) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht
            refine rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [Bool.and_comm]; exact ht)
              (rc_gate1_inter_gate2 hR hC hg1 (src_le2_isGate2 P (by omega) (.prev a) ha) hlt')
          | prev c =>
            have hca : c ≠ a := fun h => hya (by rw [h])
            exact h_stripe_case (fun _ v => cx v) c (Or.inr ⟨cx, fun _ _ => rfl⟩) hy hca hlt
        | prev c =>
          have hca : c ≠ a := fun h => hxa (by rw [h])
          cases y with
          | row ry =>
            have hlt' : LeFn (fun u v => val P a u v && bop op2 (ry u) (val P c u v)) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
              simp only [evalSrc] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases ry u <;> cases val P c u v <;> simp [bop]
            refine rectCover_sub (fun u v ht => ?_)
              (h_stripe_case (fun u _ => ry u) c (Or.inl ⟨ry, fun _ _ => rfl⟩) hx hca hlt')
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases ry u <;> cases val P c u v <;> simp [bop]
          | col cy =>
            have hlt' : LeFn (fun u v => val P a u v && bop op2 (cy v) (val P c u v)) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
              simp only [evalSrc] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases cy v <;> cases val P c u v <;> simp [bop]
            refine rectCover_sub (fun u v ht => ?_)
              (h_stripe_case (fun _ v => cy v) c (Or.inr ⟨cy, fun _ _ => rfl⟩) hx hca hlt')
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases cy v <;> cases val P c u v <;> simp [bop]
          | prev c2 =>
            have hc2a : c2 ≠ a := fun h => hya (by rw [h])
            have hcc2 : c = c2 := by have : c < 2 := hx; have : c2 < 2 := hy; omega
            subst hcc2
            have hlt' : LeFn (fun u v => evalSrc (val P) (.prev a) u v && evalSrc (val P) (.prev c) u v) M := by
              intro u v ht; apply hlt u v; (try dsimp only at ht); (try dsimp only)
              simp only [evalSrc, bop] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases val P c u v <;> simp
            refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
              (rc_pair_le2_inter P (by omega) hR hC (.prev a) (.prev c) ha hx hlt'))
            (try dsimp only at ht); (try dsimp only); simp only [evalSrc, bop] at ht ⊢; revert ht; cases op2 <;> cases val P a u v <;> cases val P c u v <;> simp
  have hlt : LeFn (fun u v => val P a u v && bop (P.op ⟨2, hk⟩) (evalSrc (val P) (P.s1 ⟨2, hk⟩) u v) (evalSrc (val P) (P.s2 ⟨2, hk⟩) u v)) M :=
    fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); rw [heq]; simpa [bop] using ht)
  exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq] at ht; simpa [bop] using ht)
    (h_bop_with_prev (P.op ⟨2, hk⟩) _ _ hwf.1 hwf.2 hlt)

lemma rc_prog_gate3 {k : Nat} (P : Prog k) (hk : 3 < k) {M : Fin 5 → Fin 5 → Bool}
    (hR : NoFullRow M) (hC : NoFullCol M) (hle : LeFn (val P 3) M) :
    RectCover M (val P 3) 3 := by
  have hwf := P.wf ⟨3, hk⟩
  have heq := val_eq P ⟨3, hk⟩
  have hsrc_le3_rc : ∀ s : Src, srcLt 3 s → LeFn (evalSrc (val P) s) M →
      RectCover M (evalSrc (val P) s) 2 := by
    intro s hs hls
    cases s with
    | row a => exact rectCover_mono (by omega) (rectCover_stripe hR hC (Or.inl ⟨a, fun _ _ => rfl⟩) hls)
    | col b => exact rectCover_mono (by omega) (rectCover_stripe hR hC (Or.inr ⟨b, fun _ _ => rfl⟩) hls)
    | prev j =>
      have hj : j < 2 ∨ j = 2 := by have : j < 3 := hs; omega
      rcases hj with hj2 | rfl
      · exact rectCover_mono (by omega) (rc_prog_le2 P hR hC j (by omega) hj2 hls)
      · exact rc_prog_gate2 P (by omega) hR hC hls
  cases ho : P.op ⟨3, hk⟩
  · have h1 : LeFn (evalSrc (val P) (P.s1 ⟨3, hk⟩)) M := fun u v ht =>
      hle u v (by rw [heq, ho]; simp [bop, ht])
    have h2 : LeFn (evalSrc (val P) (P.s2 ⟨3, hk⟩)) M := fun u v ht =>
      hle u v (by rw [heq, ho]; simp [bop, ht])
    by_cases hs1 : P.s1 ⟨3, hk⟩ = .prev 2
    · by_cases hs2 : P.s2 ⟨3, hk⟩ = .prev 2
      · rw [hs1] at h1
        refine rectCover_mono (by omega) (rectCover_sub (fun u v ht => ?_)
          (rc_prog_gate2 P (by omega) hR hC h1))
        rw [heq, ho, hs1, hs2] at ht; simp only [evalSrc, bop] at ht ⊢; revert ht; cases val P 2 u v <;> simp
      · have hs2_lt2 : srcLt 2 (P.s2 ⟨3, hk⟩) := by
          cases h : P.s2 ⟨3, hk⟩ with
          | row _ => trivial
          | col _ => trivial
          | prev j =>
            have hj : j < 3 := by have := hwf.2; rw [h] at this; exact this
            have hne : j ≠ 2 := fun he => hs2 (by rw [h, he])
            show j < 2; omega
        have hu := rectCover_or (hsrc_le3_rc _ hwf.1 h1)
          (rc_gate2 hR hC (src_le2_isGate2 P (by omega) _ hs2_lt2) h2)
        exact rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht) hu
    · have hs1_lt2 : srcLt 2 (P.s1 ⟨3, hk⟩) := by
        cases h : P.s1 ⟨3, hk⟩ with
        | row _ => trivial
        | col _ => trivial
        | prev j =>
          have hj : j < 3 := by have := hwf.1; rw [h] at this; exact this
          have hne : j ≠ 2 := fun he => hs1 (by rw [h, he])
          show j < 2; omega
      have hu := rectCover_or (rc_gate2 hR hC (src_le2_isGate2 P (by omega) _ hs1_lt2) h1)
        (hsrc_le3_rc _ hwf.2 h2)
      exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht) hu)
  · have hle' : LeFn (fun u v => evalSrc (val P) (P.s1 ⟨3, hk⟩) u v && evalSrc (val P) (P.s2 ⟨3, hk⟩) u v) M :=
      fun u v ht => hle u v (by (try dsimp only at ht); (try dsimp only); rw [heq, ho]; simpa [bop] using ht)
    have h_with_2 : ∀ s : Src, srcLt 3 s →
        LeFn (fun u v => evalSrc (val P) s u v && val P 2 u v) M →
        RectCover M (fun u v => evalSrc (val P) s u v && val P 2 u v) 3 := by
      intro s hs hls
      cases s with
      | row a => exact rc_stripe_inter_gate2_val P (by omega) hR hC (Or.inl ⟨a, fun _ _ => rfl⟩) hls
      | col b => exact rc_stripe_inter_gate2_val P (by omega) hR hC (Or.inr ⟨b, fun _ _ => rfl⟩) hls
      | prev j =>
        have hj : j < 2 ∨ j = 2 := by have : j < 3 := hs; omega
        rcases hj with hj2 | rfl
        · exact rc_prev_inter_gate2_val P (by omega) hR hC j hj2 hls
        · have hle2 : LeFn (val P 2) M := fun u v ht => hls u v (by (try dsimp only at ht); (try dsimp only); simp [evalSrc, ht])
          exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => (Bool.and_eq_true _ _).mp ht |>.1)
            (rc_prog_gate2 P (by omega) hR hC hle2))
    by_cases hs1 : P.s1 ⟨3, hk⟩ = .prev 2
    · have hle_sw : LeFn (fun u v => evalSrc (val P) (P.s2 ⟨3, hk⟩) u v && val P 2 u v) M := by
        intro u v ht; apply hle' u v; (try dsimp only at ht); (try dsimp only); rw [hs1, Bool.and_comm]; exact ht
      refine rectCover_sub (fun u v ht => ?_) (h_with_2 _ hwf.2 hle_sw)
      (try dsimp only at ht); (try dsimp only); rw [heq, ho, hs1] at ht; simp only [bop, ↓reduceIte] at ht; rw [Bool.and_comm]; exact ht
    · by_cases hs2 : P.s2 ⟨3, hk⟩ = .prev 2
      · have hle_2 : LeFn (fun u v => evalSrc (val P) (P.s1 ⟨3, hk⟩) u v && val P 2 u v) M := by
          intro u v ht; apply hle' u v; (try dsimp only at ht); (try dsimp only); rw [hs2]; exact ht
        refine rectCover_sub (fun u v ht => ?_) (h_with_2 _ hwf.1 hle_2)
        (try dsimp only at ht); (try dsimp only); rw [heq, ho, hs2] at ht; simpa [bop, evalSrc] using ht
      · have hs1_lt2 : srcLt 2 (P.s1 ⟨3, hk⟩) := by
          cases h : P.s1 ⟨3, hk⟩ with
          | row _ => trivial
          | col _ => trivial
          | prev j =>
            have hj : j < 3 := by have := hwf.1; rw [h] at this; exact this
            have hne : j ≠ 2 := fun he => hs1 (by rw [h, he])
            show j < 2; omega
        have hs2_lt2 : srcLt 2 (P.s2 ⟨3, hk⟩) := by
          cases h : P.s2 ⟨3, hk⟩ with
          | row _ => trivial
          | col _ => trivial
          | prev j =>
            have hj : j < 3 := by have := hwf.2; rw [h] at this; exact this
            have hne : j ≠ 2 := fun he => hs2 (by rw [h, he])
            show j < 2; omega
        exact rectCover_mono (by omega) (rectCover_sub (fun u v ht => by (try dsimp only at ht); (try dsimp only); rw [heq, ho] at ht; simpa [bop] using ht)
          (rc_pair_le2_inter P (by omega) hR hC _ _ hs1_lt2 hs2_lt2 hle'))

lemma rc_prog_bound {m : Nat} (P : Prog m) (hm : 0 < m) (hm4 : m ≤ 4)
    {M : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    (hle : LeFn (val P (m - 1)) M) :
    RectCover M (val P (m - 1)) (if m ≤ 2 then 1 else if m = 3 then 2 else 3) := by
  by_cases h1 : m = 1
  · subst h1; simpa using rc_prog_le2 P hR hC 0 (by omega) (by omega) hle
  · by_cases h2 : m = 2
    · subst h2; simpa using rc_prog_le2 P hR hC 1 (by omega) (by omega) hle
    · by_cases h3 : m = 3
      · subst h3; simpa using rc_prog_gate2 P (by omega) hR hC hle
      · have h4 : m = 4 := by omega
        subst h4; simpa using rc_prog_gate3 P (by omega) hR hC hle

def dualSrc : Src → Src
  | .row a => .row (fun u => !(a u))
  | .col b => .col (fun v => !(b v))
  | .prev j => .prev j

def dualProg {k : Nat} (P : Prog k) : Prog k where
  op := fun i => !(P.op i)
  s1 := fun i => dualSrc (P.s1 i)
  s2 := fun i => dualSrc (P.s2 i)
  wf := by
    intro i
    have hwf := P.wf i
    constructor
    · cases hs : P.s1 i with
      | row _ => trivial
      | col _ => trivial
      | prev j => rw [hs] at hwf; exact hwf.1
    · cases hs : P.s2 i with
      | row _ => trivial
      | col _ => trivial
      | prev j => rw [hs] at hwf; exact hwf.2

lemma val_dualProg {k : Nat} (P : Prog k) :
    ∀ i, i < k → ∀ u v, val (dualProg P) i u v = !(val P i u v) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi u v
    rw [val_eq (dualProg P) ⟨i, hi⟩ u v, val_eq P ⟨i, hi⟩ u v]
    have ho : (dualProg P).op ⟨i, hi⟩ = !(P.op ⟨i, hi⟩) := rfl
    have hs1 : (dualProg P).s1 ⟨i, hi⟩ = dualSrc (P.s1 ⟨i, hi⟩) := rfl
    have hs2 : (dualProg P).s2 ⟨i, hi⟩ = dualSrc (P.s2 ⟨i, hi⟩) := rfl
    rw [ho, hs1, hs2]
    have hev : ∀ s : Src, srcLt i s →
        evalSrc (val (dualProg P)) (dualSrc s) u v = !(evalSrc (val P) s u v) := by
      intro s hs
      cases s with
      | row a => rfl
      | col b => rfl
      | prev j =>
        have hj : j < i := hs
        exact ih j hj (by omega) u v
    rw [hev _ (P.wf ⟨i, hi⟩).1, hev _ (P.wf ⟨i, hi⟩).2]
    cases P.op ⟨i, hi⟩ <;> cases evalSrc (val P) (P.s1 ⟨i, hi⟩) u v <;>
      cases evalSrc (val P) (P.s2 ⟨i, hi⟩) u v <;> rfl

def IsFoolingSet (M : Fin 5 → Fin 5 → Bool) (F : List (Fin 5 × Fin 5)) : Prop :=
  (∀ p ∈ F, M p.1 p.2 = true) ∧
  F.Pairwise (fun p q => M p.1 q.2 = false ∨ M q.1 p.2 = false)

lemma rect_covers_le_one {M : Fin 5 → Fin 5 → Bool} (a b : Fin 5 → Bool)
    (hsub : ∀ u v, (a u && b v) = true → M u v = true) :
    ∀ F : List (Fin 5 × Fin 5),
      F.Pairwise (fun p q => M p.1 q.2 = false ∨ M q.1 p.2 = false) →
      (F.filter (fun p => a p.1 && b p.2)).length ≤ 1 := by
  intro F
  induction F with
  | nil => intro _; simp
  | cons p ps ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    simp only [List.filter_cons]
    cases hp : (a p.1 && b p.2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2
    · simp only [↓reduceIte, List.length_cons]
      have hnil : ps.filter (fun q => a q.1 && b q.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        intro hqtrue
        obtain ⟨hpa, hpb⟩ := (Bool.and_eq_true _ _).mp hp
        obtain ⟨hqa, hqb⟩ := (Bool.and_eq_true _ _).mp hqtrue
        rcases hpw.1 q hq with h1 | h2
        · have ht := hsub p.1 q.2 (by simp [hpa, hqb])
          rw [h1] at ht; cases ht
        · have ht := hsub q.1 p.2 (by simp [hqa, hpb])
          rw [h2] at ht; cases ht
      rw [hnil]; simp

lemma filter_length_le_of_rectCover {M Z : Fin 5 → Fin 5 → Bool} {r : Nat}
    (hrc : RectCover M Z r) {F : List (Fin 5 × Fin 5)} (hF : IsFoolingSet M F) :
    (F.filter (fun p => Z p.1 p.2)).length ≤ r := by
  obtain ⟨rs, hlen, hsub, hcov⟩ := hrc
  have hstep : ∀ (rs' : List ((Fin 5 → Bool) × (Fin 5 → Bool))) (L : List (Fin 5 × Fin 5)),
      L.Pairwise (fun p q => M p.1 q.2 = false ∨ M q.1 p.2 = false) →
      (∀ rc ∈ rs', ∀ u v, (rc.1 u && rc.2 v) = true → M u v = true) →
      (∀ p ∈ L, ∃ rc ∈ rs', rc.1 p.1 = true ∧ rc.2 p.2 = true) →
      L.length ≤ rs'.length := by
    intro rs'
    induction rs' with
    | nil =>
      intro L _ _ hcov'
      cases L with
      | nil => simp
      | cons p ps =>
        obtain ⟨rc, hrc, _⟩ := hcov' p List.mem_cons_self
        cases hrc
    | cons rc rest ih =>
      intro L hpw hsub' hcov'
      let L1 := L.filter (fun p => rc.1 p.1 && rc.2 p.2)
      let L2 := L.filter (fun p => !(rc.1 p.1 && rc.2 p.2))
      have hsplit : L.length = L1.length + L2.length := by
        clear hpw hsub' hcov' ih
        induction L with
        | nil => simp [L1, L2]
        | cons x xs ihL =>
          simp only [L1, L2, List.filter_cons]
          cases (rc.1 x.1 && rc.2 x.2) <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true, List.length_cons] <;> omega
      have h1 : L1.length ≤ 1 :=
        rect_covers_le_one rc.1 rc.2 (hsub' rc List.mem_cons_self) L hpw
      have hpw2 : L2.Pairwise (fun p q => M p.1 q.2 = false ∨ M q.1 p.2 = false) :=
        List.Pairwise.filter _ hpw
      have hcov2 : ∀ p ∈ L2, ∃ rc' ∈ rest, rc'.1 p.1 = true ∧ rc'.2 p.2 = true := by
        intro p hp
        have hp' := List.mem_filter.mp hp
        obtain ⟨rc', hrc', ha, hb⟩ := hcov' p hp'.1
        rcases List.mem_cons.mp hrc' with rfl | hrest
        · have : (rc'.1 p.1 && rc'.2 p.2) = true := by simp [ha, hb]
          rw [this] at hp'; simp at hp'
        · exact ⟨rc', hrest, ha, hb⟩
      have h2 : L2.length ≤ rest.length :=
        ih L2 hpw2 (fun rc' hrc' => hsub' rc' (List.mem_cons_of_mem rc hrc')) hcov2
      simp only [List.length_cons]; omega
  have hLpw : (F.filter (fun p => Z p.1 p.2)).Pairwise
      (fun p q => M p.1 q.2 = false ∨ M q.1 p.2 = false) :=
    List.Pairwise.filter _ hF.2
  have hLcov : ∀ p ∈ F.filter (fun p => Z p.1 p.2),
      ∃ rc ∈ rs, rc.1 p.1 = true ∧ rc.2 p.2 = true := by
    intro p hp
    exact hcov p.1 p.2 (List.mem_filter.mp hp).2
  exact Nat.le_trans (hstep rs _ hLpw hsub hLcov) hlen

def foolD1 : List (Fin 5 × Fin 5) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
def foolF0 : List (Fin 5 × Fin 5) := [(0, 2), (1, 0), (2, 3), (3, 4), (4, 1)]
def dualTarget (u v : Fin 5) : Bool := !(targetVal u v)

lemma isFoolingSet_D1 : IsFoolingSet targetVal foolD1 := by unfold IsFoolingSet; decide
lemma isFoolingSet_F0 : IsFoolingSet dualTarget foolF0 := by unfold IsFoolingSet; decide

lemma dualTarget_noFullRow : NoFullRow dualTarget := by
  intro u; obtain ⟨v, hv⟩ := target_row_has_true u
  exact ⟨v, by simp [dualTarget, hv]⟩

lemma dualTarget_noFullCol : NoFullCol dualTarget := by
  intro v; obtain ⟨u, hu⟩ := target_col_has_true v
  exact ⟨u, by simp [dualTarget, hu]⟩

lemma filter_or_ge {L : List (Fin 5 × Fin 5)} (f g : Fin 5 → Fin 5 → Bool)
    (h : ∀ p ∈ L, f p.1 p.2 = true ∨ g p.1 p.2 = true) :
    L.length ≤ (L.filter (fun p => f p.1 p.2)).length + (L.filter (fun p => g p.1 p.2)).length := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have hp := h p List.mem_cons_self
    simp only [List.filter_cons, List.length_cons]
    cases hf : f p.1 p.2 <;> cases hg : g p.1 p.2 <;> simp_all <;> omega

def markCone {k : Nat} (P : Prog k) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, m => m
  | i + 1, m =>
    let m' :=
      if m i then
        if h : i < k then
          let m1 := match P.s1 ⟨i, h⟩ with | .prev j => fun x => m x || decide (x = j) | _ => m
          match P.s2 ⟨i, h⟩ with | .prev j => fun x => m1 x || decide (x = j) | _ => m1
        else m
      else m
    markCone P i m'

lemma markCone_mono {k : Nat} (P : Prog k) :
    ∀ n m x, m x = true → markCone P n m x = true := by
  intro n
  induction n with
  | zero => intro m x hx; exact hx
  | succ n' ih =>
    intro m x hx
    unfold markCone
    apply ih
    split_ifs with h1 h2
    · cases P.s2 ⟨n', h2⟩ with
      | row _ =>
        cases P.s1 ⟨n', h2⟩ with
        | row _ => exact hx
        | col _ => exact hx
        | prev j => simp [hx]
      | col _ =>
        cases P.s1 ⟨n', h2⟩ with
        | row _ => exact hx
        | col _ => exact hx
        | prev j => simp [hx]
      | prev j2 =>
        cases P.s1 ⟨n', h2⟩ with
        | row _ => simp [hx]
        | col _ => simp [hx]
        | prev j1 => simp [hx]
    · exact hx
    · exact hx

lemma markCone_eq_above {k : Nat} (P : Prog k) :
    ∀ n m x, n ≤ x → markCone P n m x = m x := by
  intro n
  induction n with
  | zero => intro m x _; rfl
  | succ n' ih =>
    intro m x hx
    unfold markCone
    rw [ih _ x (by omega)]
    split_ifs with h1 h2
    · have hwf := P.wf ⟨n', h2⟩
      cases hs2 : P.s2 ⟨n', h2⟩ with
      | row _ =>
        cases hs1 : P.s1 ⟨n', h2⟩ with
        | row _ => rfl
        | col _ => rfl
        | prev j1 =>
          have hj1 : j1 < n' := by rw [hs1] at hwf; exact hwf.1
          have hne : x ≠ j1 := by omega
          simp [hne]
      | col _ =>
        cases hs1 : P.s1 ⟨n', h2⟩ with
        | row _ => rfl
        | col _ => rfl
        | prev j1 =>
          have hj1 : j1 < n' := by rw [hs1] at hwf; exact hwf.1
          have hne : x ≠ j1 := by omega
          simp [hne]
      | prev j2 =>
        have hj2 : j2 < n' := by rw [hs2] at hwf; exact hwf.2
        have hne2 : x ≠ j2 := by omega
        cases hs1 : P.s1 ⟨n', h2⟩ with
        | row _ => simp [hne2]
        | col _ => simp [hne2]
        | prev j1 =>
          have hj1 : j1 < n' := by rw [hs1] at hwf; exact hwf.1
          have hne1 : x ≠ j1 := by omega
          simp [hne1, hne2]
    · rfl
    · rfl

lemma markCone_closed {k : Nat} (P : Prog k) :
    ∀ n m i (hi : i < k), i < n → markCone P n m i = true →
      (∀ j, P.s1 ⟨i, hi⟩ = .prev j → markCone P n m j = true) ∧
      (∀ j, P.s2 ⟨i, hi⟩ = .prev j → markCone P n m j = true) := by
  intro n
  induction n with
  | zero => intro m i _ hi; omega
  | succ n' ih =>
    intro m i hi hin hmark
    unfold markCone at hmark ⊢
    by_cases heq : i = n'
    · subst heq
      have hmi : m i = true := by
        rw [markCone_eq_above P i _ i (Nat.le_refl i)] at hmark
        split_ifs at hmark with hm1
        · exact hm1
        · exact hmark
      simp only [hmi, ↓reduceIte, hi, dite_true]
      constructor
      · intro j hj
        apply markCone_mono P i
        rw [hj]
        cases P.s2 ⟨i, hi⟩ <;> simp
      · intro j hj
        apply markCone_mono P i
        rw [hj]
        simp
    · exact ih _ i hi (by omega) hmark

def coneMask {k : Nat} (P : Prog k) (g : Nat) : Nat → Bool :=
  markCone P k (fun x => decide (x = g))

def coneNodes {k : Nat} (P : Prog k) (g : Nat) : List Nat :=
  (List.range k).filter (coneMask P g)

def posInList (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else posInList x ys + 1

lemma posInList_lt_and_get (L : List Nat) (hsort : L.Pairwise (· < ·)) :
    ∀ x ∈ L, ∃ h : posInList x L < L.length, L[posInList x L]'h = x := by
  induction L with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    rw [List.pairwise_cons] at hsort
    by_cases hxy : x = y
    · subst hxy
      exact ⟨by simp [posInList], by simp [posInList]⟩
    · have hxys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact False.elim (hxy rfl)
        · exact h
      obtain ⟨hlt, hget⟩ := ih hsort.2 x hxys
      refine ⟨by simp [posInList, hxy]; omega, ?_⟩
      simpa [posInList, hxy] using hget

lemma posInList_strict_mono (L : List Nat) (hsort : L.Pairwise (· < ·)) :
    ∀ x ∈ L, ∀ y ∈ L, x < y → posInList x L < posInList y L := by
  induction L with
  | nil => intro x hx; cases hx
  | cons z zs ih =>
    intro x hx y hy hxy
    rw [List.pairwise_cons] at hsort
    by_cases hxz : x = z
    · subst hxz
      have hyz : y ≠ x := by omega
      simp [posInList, hyz]
    · have hxzs : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
      have hyz : y ≠ z := by
        intro heq; subst heq
        have := hsort.1 x hxzs; omega
      have hyzs : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
      simp only [posInList, hxz, hyz, ↓reduceIte]
      have := ih hsort.2 x hxzs y hyzs hxy
      omega

lemma list_range_pairwise_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp ha
    have hb' : b = n' := by simpa using hb
    omega

def remapSrc (L : List Nat) : Src → Src
  | .row a => .row a
  | .col b => .col b
  | .prev j => .prev (posInList j L)

def extractConeProg {k : Nat} (P : Prog k) (g : Nat) : Prog (coneNodes P g).length :=
  let L := coneNodes P g
  have hsort : L.Pairwise (· < ·) := List.Pairwise.filter _ (list_range_pairwise_lt k)
  have hmem_lt : ∀ i : Fin L.length, L[i.val] < k := by
    intro i
    have hm : L[i.val] ∈ L := List.getElem_mem i.isLt
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  have hmem_mask : ∀ i : Fin L.length, coneMask P g L[i.val] = true := by
    intro i
    have hm : L[i.val] ∈ L := List.getElem_mem i.isLt
    exact (List.mem_filter.mp hm).2
  { op := fun i => P.op ⟨L[i.val], hmem_lt i⟩
    s1 := fun i => remapSrc L (P.s1 ⟨L[i.val], hmem_lt i⟩)
    s2 := fun i => remapSrc L (P.s2 ⟨L[i.val], hmem_lt i⟩)
    wf := by
      intro i
      have hlt_i := hmem_lt i
      have hwf := P.wf ⟨L[i.val], hlt_i⟩
      have hcl := markCone_closed P k (fun x => decide (x = g)) L[i.val] hlt_i hlt_i (hmem_mask i)
      have hpos_i : posInList L[i.val] L = i.val := by
        obtain ⟨hpl, hget⟩ := posInList_lt_and_get L hsort L[i.val] (List.getElem_mem i.isLt)
        by_contra hne
        have hlt_or : posInList L[i.val] L < i.val ∨ i.val < posInList L[i.val] L := by omega
        rcases hlt_or with h1 | h2
        · have := List.pairwise_iff_getElem.mp hsort _ _ hpl i.isLt h1
          rw [hget] at this; omega
        · have := List.pairwise_iff_getElem.mp hsort _ _ i.isLt hpl h2
          rw [hget] at this; omega
      constructor
      · cases hs : P.s1 ⟨L[i.val], hlt_i⟩ with
        | row _ => trivial
        | col _ => trivial
        | prev j =>
          have hj_lt : j < L[i.val] := by rw [hs] at hwf; exact hwf.1
          have hj_mask : coneMask P g j = true := hcl.1 j hs
          have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hj_mask⟩
          show posInList j L < i.val
          rw [← hpos_i]
          exact posInList_strict_mono L hsort j hj_mem L[i.val] (List.getElem_mem i.isLt) hj_lt
      · cases hs : P.s2 ⟨L[i.val], hlt_i⟩ with
        | row _ => trivial
        | col _ => trivial
        | prev j =>
          have hj_lt : j < L[i.val] := by rw [hs] at hwf; exact hwf.2
          have hj_mask : coneMask P g j = true := hcl.2 j hs
          have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hj_mask⟩
          show posInList j L < i.val
          rw [← hpos_i]
          exact posInList_strict_mono L hsort j hj_mem L[i.val] (List.getElem_mem i.isLt) hj_lt }

lemma val_extractCone {k : Nat} (P : Prog k) (g : Nat) :
    ∀ i (hi : i < (coneNodes P g).length),
      val (extractConeProg P g) i = val P (coneNodes P g)[i] := by
  let L := coneNodes P g
  have hsort : L.Pairwise (· < ·) := List.Pairwise.filter _ (list_range_pairwise_lt k)
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hmem : L[i] ∈ L := List.getElem_mem hi
    have hlt_k : L[i] < k := List.mem_range.mp (List.mem_filter.mp hmem).1
    have hmask : coneMask P g L[i] = true := (List.mem_filter.mp hmem).2
    have hcl := markCone_closed P k (fun x => decide (x = g)) L[i] hlt_k hlt_k hmask
    funext u v
    rw [val_eq (extractConeProg P g) ⟨i, hi⟩ u v, val_eq P ⟨L[i], hlt_k⟩ u v]
    have hwf_e := (extractConeProg P g).wf ⟨i, hi⟩
    have hwf_p := P.wf ⟨L[i], hlt_k⟩
    have hev : ∀ s : Src, srcLt L[i] s →
        (∀ j, s = .prev j → coneMask P g j = true) →
        srcLt i (remapSrc L s) →
        evalSrc (val (extractConeProg P g)) (remapSrc L s) u v = evalSrc (val P) s u v := by
      intro s hs hcm hlt_i
      cases s with
      | row a => rfl
      | col b => rfl
      | prev j =>
        show val (extractConeProg P g) (posInList j L) u v = val P j u v
        have hj_lt : j < L[i] := hs
        have hpos_lt : posInList j L < i := hlt_i
        have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hcm j rfl⟩
        obtain ⟨hpl, hget⟩ := posInList_lt_and_get L hsort j hj_mem
        rw [ih (posInList j L) hpos_lt hpl, hget]
    exact congrArg₂ (bop (P.op ⟨L[i], hlt_k⟩))
      (hev _ hwf_p.1 hcl.1 hwf_e.1) (hev _ hwf_p.2 hcl.2 hwf_e.2)

lemma coneNodes_last_eq {k : Nat} (P : Prog k) (g : Nat) (hg : g < k) :
    ∃ hpos : 0 < (coneNodes P g).length,
      (coneNodes P g)[(coneNodes P g).length - 1]'(by omega) = g := by
  let L := coneNodes P g
  have hsort : L.Pairwise (· < ·) := List.Pairwise.filter _ (list_range_pairwise_lt k)
  have hg_mask : coneMask P g g = true := markCone_mono P k (fun x => decide (x = g)) g (by simp)
  have hg_mem : g ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hg, hg_mask⟩
  have hpos : 0 < L.length := List.length_pos_of_mem hg_mem
  refine ⟨hpos, ?_⟩
  have hle : ∀ x ∈ L, x ≤ g := by
    intro x hx
    have hxm : coneMask P g x = true := (List.mem_filter.mp hx).2
    by_contra hgt
    have hgt' : g < x := by omega
    have hzero : markCone P k (fun y => decide (y = g)) x = false := by
      have heq_rec : ∀ n, g < n → ∀ m, (∀ y, g < y → m y = false) → ∀ z, g < z → markCone P n m z = false := by
        intro n
        induction n with
        | zero => intro _ _ hm z hz; exact hm z hz
        | succ n' ih =>
          intro hgn m hm z hz
          unfold markCone
          by_cases hgn' : g < n'
          · apply ih hgn'
            · intro y hy
              have hmn' : m n' = false := hm n' hgn'
              simp [hmn', hm y hy]
            · exact hz
          · have hneq : n' = g := by omega
            subst hneq
            rw [markCone_eq_above P n' _ z (by omega)]
            simp only [hg, dite_true]
            split_ifs with h1
            · have hwf := P.wf ⟨n', hg⟩
              cases hs2 : P.s2 ⟨n', hg⟩ with
              | row _ =>
                cases hs1 : P.s1 ⟨n', hg⟩ with
                | row _ => exact hm z hz
                | col _ => exact hm z hz
                | prev j1 =>
                  have : j1 < n' := by rw [hs1] at hwf; exact hwf.1
                  have hne : z ≠ j1 := by omega
                  simp [hm z hz, hne]
              | col _ =>
                cases hs1 : P.s1 ⟨n', hg⟩ with
                | row _ => exact hm z hz
                | col _ => exact hm z hz
                | prev j1 =>
                  have : j1 < n' := by rw [hs1] at hwf; exact hwf.1
                  have hne : z ≠ j1 := by omega
                  simp [hm z hz, hne]
              | prev j2 =>
                have : j2 < n' := by rw [hs2] at hwf; exact hwf.2
                have hne2 : z ≠ j2 := by omega
                cases hs1 : P.s1 ⟨n', hg⟩ with
                | row _ => simp [hm z hz, hne2]
                | col _ => simp [hm z hz, hne2]
                | prev j1 =>
                  have : j1 < n' := by rw [hs1] at hwf; exact hwf.1
                  have hne1 : z ≠ j1 := by omega
                  simp [hm z hz, hne1, hne2]
            · exact hm z hz
      exact heq_rec k hg (fun y => decide (y = g)) (fun y hy => by simp [Nat.ne_of_gt hy]) x hgt'
    unfold coneMask at hxm
    rw [hzero] at hxm; cases hxm
  obtain ⟨hpl, hget⟩ := posInList_lt_and_get L hsort g hg_mem
  by_cases heq : posInList g L = L.length - 1
  · have hsame : L[L.length - 1]'(by omega) = L[posInList g L]'hpl := by congr 1; exact heq.symm
    exact hsame.trans hget
  · have hlt : posInList g L < L.length - 1 := by omega
    have hgt_last := List.pairwise_iff_getElem.mp hsort _ _ hpl (by omega) hlt
    rw [hget] at hgt_last
    have hle_last := hle _ (List.getElem_mem (by omega : L.length - 1 < L.length))
    omega

lemma coneNodes_len_le_k3 {k : Nat} (P : Prog k) (hk : 3 ≤ k) :
    (coneNodes P (k - 3)).length ≤ k - 2 := by
  have hsub : ∀ x ∈ coneNodes P (k - 3), x < k - 2 := by
    intro x hx
    have hsort : (coneNodes P (k - 3)).Pairwise (· < ·) := List.Pairwise.filter _ (list_range_pairwise_lt k)
    obtain ⟨hpos, hlast⟩ := coneNodes_last_eq P (k - 3) (by omega)
    obtain ⟨hpl, hget⟩ := posInList_lt_and_get _ hsort x hx
    by_cases heq : posInList x (coneNodes P (k - 3)) = (coneNodes P (k - 3)).length - 1
    · have hsame : (coneNodes P (k - 3))[posInList x (coneNodes P (k - 3))]'hpl =
          (coneNodes P (k - 3))[(coneNodes P (k - 3)).length - 1]'(by omega) := by congr 1
      rw [hget, hlast] at hsame; omega
    · have hlt := List.pairwise_iff_getElem.mp hsort _ _ hpl (by omega) (by omega : posInList x (coneNodes P (k - 3)) < (coneNodes P (k - 3)).length - 1)
      rw [hget, hlast] at hlt; omega
  have hlen : ∀ (n : Nat) (f : Nat → Bool) (b : Nat),
      (∀ x, x < n → f x = true → x < b) →
      ((List.range n).filter f).length ≤ b := by
    intro n f b hb
    have h1 : (List.range n).filter f = (List.range (min n b)).filter f := by
      have hge : ∀ m, min n b ≤ m → m ≤ n → (List.range m).filter f = (List.range (min n b)).filter f := by
        intro m h1 h2
        induction m with
        | zero => have : min n b = 0 := by omega
                  rw [this]
        | succ m' ih =>
          by_cases heq : m' + 1 = min n b
          · rw [heq]
          · rw [List.range_succ, List.filter_append]
            have hf : f m' = false := by
              cases hfm : f m'
              · rfl
              · have := hb m' (by omega) hfm; omega
            simp [hf, ih (by omega) (by omega)]
      exact hge n (Nat.min_le_left n b) (Nat.le_refl n)
    rw [h1]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.min_le_right n b)
  exact hlen k (coneMask P (k - 3)) (k - 2) (fun x hx hfx =>
    hsub x (List.mem_filter.mpr ⟨List.mem_range.mpr hx, hfx⟩))

lemma markCone_arg_eq {k : Nat} (P : Prog k) {n1 n2 : Nat} (h : n1 = n2) (m : Nat → Bool) :
    markCone P n1 m = markCone P n2 m := by
  subst h; rfl

lemma coneMask_k2_not_k3 {k : Nat} (P : Prog k) (hk : 3 ≤ k)
    (hn1 : P.s1 ⟨k - 2, by omega⟩ ≠ .prev (k - 3))
    (hn2 : P.s2 ⟨k - 2, by omega⟩ ≠ .prev (k - 3)) :
    coneMask P (k - 2) (k - 3) = false := by
  unfold coneMask
  have h1 : markCone P k (fun x => decide (x = k - 2)) =
      markCone P (k - 1) (fun x => decide (x = k - 2)) := by
    have hne : decide (k - 1 = k - 2) = false := by simp; omega
    calc markCone P k (fun x => decide (x = k - 2))
        = markCone P ((k - 1) + 1) (fun x => decide (x = k - 2)) :=
            markCone_arg_eq P (by omega) _
      _ = markCone P (k - 1) (if decide (k - 1 = k - 2) then _ else fun x => decide (x = k - 2)) := rfl
      _ = markCone P (k - 1) (fun x => decide (x = k - 2)) := by simp [hne]
  rw [h1, markCone_arg_eq P (show k - 1 = (k - 2) + 1 by omega)]
  unfold markCone
  have h2 : k - 2 < k := by omega
  simp only [decide_true, ↓reduceIte, h2, dite_true]
  set m' : Nat → Bool :=
    let m1 := match P.s1 ⟨k - 2, h2⟩ with
      | .prev j => fun x => decide (x = k - 2) || decide (x = j)
      | _ => fun x => decide (x = k - 2)
    match P.s2 ⟨k - 2, h2⟩ with
    | .prev j => fun x => m1 x || decide (x = j)
    | _ => m1
  have hm'_false : m' (k - 3) = false := by
    have hne32 : decide (k - 3 = k - 2) = false := by simp; omega
    dsimp only [m']
    cases hs2 : P.s2 ⟨k - 2, h2⟩ with
    | row _ =>
      cases hs1 : P.s1 ⟨k - 2, h2⟩ with
      | row _ => exact hne32
      | col _ => exact hne32
      | prev j1 =>
        have hj1 : j1 ≠ k - 3 := fun he => hn1 (by rw [hs1, he])
        have hne : k - 3 ≠ j1 := fun he => hj1 he.symm
        simp [hne32, hne]
    | col _ =>
      cases hs1 : P.s1 ⟨k - 2, h2⟩ with
      | row _ => exact hne32
      | col _ => exact hne32
      | prev j1 =>
        have hj1 : j1 ≠ k - 3 := fun he => hn1 (by rw [hs1, he])
        have hne : k - 3 ≠ j1 := fun he => hj1 he.symm
        simp [hne32, hne]
    | prev j2 =>
      have hj2 : j2 ≠ k - 3 := fun he => hn2 (by rw [hs2, he])
      have hne2 : k - 3 ≠ j2 := fun he => hj2 he.symm
      cases hs1 : P.s1 ⟨k - 2, h2⟩ with
      | row _ => simp [hne32, hne2]
      | col _ => simp [hne32, hne2]
      | prev j1 =>
        have hj1 : j1 ≠ k - 3 := fun he => hn1 (by rw [hs1, he])
        have hne1 : k - 3 ≠ j1 := fun he => hj1 he.symm
        simp [hne32, hne1, hne2]
  rw [markCone_arg_eq P (show k - 2 = (k - 3) + 1 by omega)]
  unfold markCone
  simp only [hm'_false, Bool.false_eq_true, ↓reduceIte]
  rw [markCone_eq_above P (k - 3) m' (k - 3) (Nat.le_refl _)]
  exact hm'_false

lemma coneNodes_len_le_k2 {k : Nat} (P : Prog k) (hk : 3 ≤ k)
    (hn1 : P.s1 ⟨k - 2, by omega⟩ ≠ .prev (k - 3))
    (hn2 : P.s2 ⟨k - 2, by omega⟩ ≠ .prev (k - 3)) :
    (coneNodes P (k - 2)).length ≤ k - 2 := by
  have hnotk1 : coneMask P (k - 2) (k - 1) = false := by
    have hlast := coneNodes_last_eq P (k - 2) (by omega)
    by_contra h
    have ht : coneMask P (k - 2) (k - 1) = true := by cases hm : coneMask P (k - 2) (k - 1) <;> simp_all
    have hmem : k - 1 ∈ coneNodes P (k - 2) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ht⟩
    have hsort : (coneNodes P (k - 2)).Pairwise (· < ·) := List.Pairwise.filter _ (list_range_pairwise_lt k)
    obtain ⟨hpos, hlt_last⟩ := hlast
    obtain ⟨hpl, hget⟩ := posInList_lt_and_get _ hsort (k - 1) hmem
    by_cases heq : posInList (k - 1) (coneNodes P (k - 2)) = (coneNodes P (k - 2)).length - 1
    · have hsame : (coneNodes P (k - 2))[posInList (k - 1) (coneNodes P (k - 2))]'hpl =
          (coneNodes P (k - 2))[(coneNodes P (k - 2)).length - 1]'(by omega) := by congr 1
      rw [hget, hlt_last] at hsame; omega
    · have hlt := List.pairwise_iff_getElem.mp hsort _ _ hpl (by omega) (by omega : posInList (k - 1) (coneNodes P (k - 2)) < (coneNodes P (k - 2)).length - 1)
      rw [hget, hlt_last] at hlt; omega
  have hnotk3 := coneMask_k2_not_k3 P hk hn1 hn2
  have hdecomp : List.range k = List.range (k - 3) ++ [k - 3, k - 2, k - 1] := by
    have hk1 : k = (k - 3) + 3 := by omega
    conv_lhs => rw [hk1]
    rw [List.range_succ, List.range_succ, List.range_succ]
    have h1 : k - 3 + 2 = k - 1 := by omega
    have h2 : k - 3 + 1 = k - 2 := by omega
    simp [h1, h2, List.append_assoc]
  unfold coneNodes
  rw [hdecomp, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, hnotk3, hnotk1, Bool.false_eq_true, ↓reduceIte,
    List.length_append]
  have hle : ((List.range (k - 3)).filter (coneMask P (k - 2))).length ≤ k - 3 :=
    Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_range])
  cases coneMask P (k - 2) (k - 2) <;> simp <;> omega

lemma fool_bound_of_cone {k : Nat} (P : Prog k) (g : Nat) (hg : g < k)
    (hlen4 : (coneNodes P g).length ≤ 4)
    {M : Fin 5 → Fin 5 → Bool} (hR : NoFullRow M) (hC : NoFullCol M)
    {F : List (Fin 5 × Fin 5)} (hF : IsFoolingSet M F)
    (hle : LeFn (val P g) M) :
    (F.filter (fun p => val P g p.1 p.2)).length ≤
      (if (coneNodes P g).length ≤ 2 then 1 else if (coneNodes P g).length = 3 then 2 else 3) := by
  obtain ⟨hpos, hlast⟩ := coneNodes_last_eq P g hg
  let Q := extractConeProg P g
  have hval : val Q ((coneNodes P g).length - 1) = val P g := by
    rw [val_extractCone P g ((coneNodes P g).length - 1) (by omega), hlast]
  have hleQ : LeFn (val Q ((coneNodes P g).length - 1)) M := by rw [hval]; exact hle
  have hrc := rc_prog_bound Q hpos hlen4 hR hC hleQ
  rw [hval] at hrc
  exact filter_length_le_of_rectCover hrc hF

lemma cone_forces_k6 {k : Nat} (P : Prog k) (hk6 : k ≤ 6) (hk3 : 3 ≤ k)
    (hvalT : ∀ u v, val P (k - 1) u v = targetVal u v)
    (hs1 : P.s1 ⟨k - 1, by omega⟩ = .prev (k - 3))
    (hs2 : P.s2 ⟨k - 1, by omega⟩ = .prev (k - 2))
    (hn1 : P.s1 ⟨k - 2, by omega⟩ ≠ .prev (k - 3))
    (hn2 : P.s2 ⟨k - 2, by omega⟩ ≠ .prev (k - 3)) :
    k = 6 ∧ 3 ≤ (coneNodes P (k - 3)).length ∧ 3 ≤ (coneNodes P (k - 2)).length ∧
      ((coneNodes P (k - 3)).length = 4 ∨ (coneNodes P (k - 2)).length = 4) := by
  have hc3_le : (coneNodes P (k - 3)).length ≤ k - 2 := coneNodes_len_le_k3 P hk3
  have hc2_le : (coneNodes P (k - 2)).length ≤ k - 2 := coneNodes_len_le_k2 P hk3 hn1 hn2
  have hc3_4 : (coneNodes P (k - 3)).length ≤ 4 := by omega
  have hc2_4 : (coneNodes P (k - 2)).length ≤ 4 := by omega
  have hsum5 :
      5 ≤ (if (coneNodes P (k - 3)).length ≤ 2 then 1 else if (coneNodes P (k - 3)).length = 3 then 2 else 3) +
          (if (coneNodes P (k - 2)).length ≤ 2 then 1 else if (coneNodes P (k - 2)).length = 3 then 2 else 3) := by
    cases hop : P.op ⟨k - 1, by omega⟩
    · have hle3 : LeFn (val P (k - 3)) targetVal := by
        intro u v ht
        rw [← hvalT u v, val_eq P ⟨k - 1, by omega⟩ u v, hop, hs1, hs2]
        simp [evalSrc, bop, ht]
      have hle2 : LeFn (val P (k - 2)) targetVal := by
        intro u v ht
        rw [← hvalT u v, val_eq P ⟨k - 1, by omega⟩ u v, hop, hs1, hs2]
        simp [evalSrc, bop, ht]
      have hb3 := fool_bound_of_cone P (k - 3) (by omega) hc3_4 target_row_has_false target_col_has_false isFoolingSet_D1 hle3
      have hb2 := fool_bound_of_cone P (k - 2) (by omega) hc2_4 target_row_has_false target_col_has_false isFoolingSet_D1 hle2
      have hcov : ∀ p ∈ foolD1, val P (k - 3) p.1 p.2 = true ∨ val P (k - 2) p.1 p.2 = true := by
        intro p hp
        have hpt := isFoolingSet_D1.1 p hp
        rw [← hvalT p.1 p.2, val_eq P ⟨k - 1, by omega⟩ p.1 p.2, hop, hs1, hs2] at hpt
        simp only [evalSrc, bop, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hpt
        exact hpt
      have hge := filter_or_ge (val P (k - 3)) (val P (k - 2)) hcov
      have hlenD : foolD1.length = 5 := rfl
      omega
    · let Pd := dualProg P
      have hmask_d : ∀ g, coneNodes Pd g = coneNodes P g := by
        intro g
        unfold coneNodes coneMask
        congr 1; funext x
        have hrec : ∀ n m, markCone Pd n m = markCone P n m := by
          intro n
          induction n with
          | zero => intro m; rfl
          | succ n' ih =>
            intro m; unfold markCone; rw [ih]
            congr 1; split_ifs with h1 h2
            · simp only [Pd, dualProg]
              cases P.s2 ⟨n', h2⟩ <;> cases P.s1 ⟨n', h2⟩ <;> rfl
            · rfl
            · rfl
        exact congrFun (hrec k _) x
      have hle3 : LeFn (val Pd (k - 3)) dualTarget := by
        intro u v ht
        rw [val_dualProg P (k - 3) (by omega)] at ht
        have hval_f : val P (k - 3) u v = false := by cases h : val P (k - 3) u v <;> simp_all
        have hT := hvalT u v
        rw [val_eq P ⟨k - 1, by omega⟩ u v, hop, hs1, hs2] at hT
        simp [evalSrc, bop, hval_f] at hT
        simp [dualTarget, ← hT]
      have hle2 : LeFn (val Pd (k - 2)) dualTarget := by
        intro u v ht
        rw [val_dualProg P (k - 2) (by omega)] at ht
        have hval_f : val P (k - 2) u v = false := by cases h : val P (k - 2) u v <;> simp_all
        have hT := hvalT u v
        rw [val_eq P ⟨k - 1, by omega⟩ u v, hop, hs1, hs2] at hT
        simp [evalSrc, bop, hval_f] at hT
        simp [dualTarget, ← hT]
      have hb3 := fool_bound_of_cone Pd (k - 3) (by omega) (by rw [hmask_d]; exact hc3_4)
        dualTarget_noFullRow dualTarget_noFullCol isFoolingSet_F0 hle3
      have hb2 := fool_bound_of_cone Pd (k - 2) (by omega) (by rw [hmask_d]; exact hc2_4)
        dualTarget_noFullRow dualTarget_noFullCol isFoolingSet_F0 hle2
      rw [hmask_d] at hb3 hb2
      have hcov : ∀ p ∈ foolF0, val Pd (k - 3) p.1 p.2 = true ∨ val Pd (k - 2) p.1 p.2 = true := by
        intro p hp
        have hpt := isFoolingSet_F0.1 p hp
        have hTf : targetVal p.1 p.2 = false := by
          unfold dualTarget at hpt; cases h : targetVal p.1 p.2 <;> simp_all
        rw [← hvalT p.1 p.2, val_eq P ⟨k - 1, by omega⟩ p.1 p.2, hop, hs1, hs2] at hTf
        simp only [evalSrc, bop, ↓reduceIte] at hTf
        rw [val_dualProg P (k - 3) (by omega), val_dualProg P (k - 2) (by omega)]
        cases h3v : val P (k - 3) p.1 p.2 <;> cases h2v : val P (k - 2) p.1 p.2 <;> simp_all
      have hge := filter_or_ge (val Pd (k - 3)) (val Pd (k - 2)) hcov
      have hlenF : foolF0.length = 5 := rfl
      omega
  split_ifs at hsum5 <;> omega

def srcCode : Src → Nat
  | .row _ => 5
  | .col _ => 5
  | .prev j => j

def needSwapSrc : Src → Src → Bool
  | .col _, .row _ => true
  | .prev _, .row _ => true
  | .prev _, .col _ => true
  | .prev a, .prev b => decide (b < a)
  | _, _ => false

def normGateS1 (s1 s2 : Src) : Src := if needSwapSrc s1 s2 then s2 else s1
def normGateS2 (s1 s2 : Src) : Src := if needSwapSrc s1 s2 then s1 else s2

def normProg6 (P : Prog 6) : Prog 6 where
  op := P.op
  s1 := fun i => if i.val < 5 then normGateS1 (P.s1 i) (P.s2 i) else P.s1 i
  s2 := fun i => if i.val < 5 then normGateS2 (P.s1 i) (P.s2 i) else P.s2 i
  wf := by
    intro i
    have hwf := P.wf i
    by_cases h5 : i.val < 5
    · simp only [h5, ↓reduceIte, normGateS1, normGateS2]
      cases needSwapSrc (P.s1 i) (P.s2 i)
      · exact hwf
      · exact ⟨hwf.2, hwf.1⟩
    · simp only [h5, ↓reduceIte]; exact hwf

lemma val_normProg6 (P : Prog 6) : ∀ i, i < 6 → val (normProg6 P) i = val P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    funext u v
    rw [val_eq (normProg6 P) ⟨i, hi⟩ u v, val_eq P ⟨i, hi⟩ u v]
    have hcongr : ∀ j, j < i → val (normProg6 P) j = val P j := fun j hj => ih j hj (by omega)
    have ho : (normProg6 P).op ⟨i, hi⟩ = P.op ⟨i, hi⟩ := rfl
    by_cases h5 : i < 5
    · cases hsw : needSwapSrc (P.s1 ⟨i, hi⟩) (P.s2 ⟨i, hi⟩)
      · have hs1 : (normProg6 P).s1 ⟨i, hi⟩ = P.s1 ⟨i, hi⟩ := by simp [normProg6, h5, normGateS1, hsw]
        have hs2 : (normProg6 P).s2 ⟨i, hi⟩ = P.s2 ⟨i, hi⟩ := by simp [normProg6, h5, normGateS2, hsw]
        rw [ho, hs1, hs2, evalSrc_congr (P.wf ⟨i, hi⟩).1 hcongr, evalSrc_congr (P.wf ⟨i, hi⟩).2 hcongr]
      · have hs1 : (normProg6 P).s1 ⟨i, hi⟩ = P.s2 ⟨i, hi⟩ := by simp [normProg6, h5, normGateS1, hsw]
        have hs2 : (normProg6 P).s2 ⟨i, hi⟩ = P.s1 ⟨i, hi⟩ := by simp [normProg6, h5, normGateS2, hsw]
        rw [ho, hs1, hs2, evalSrc_congr (P.wf ⟨i, hi⟩).2 hcongr, evalSrc_congr (P.wf ⟨i, hi⟩).1 hcongr]
        exact bop_comm _ _ _
    · have hs1 : (normProg6 P).s1 ⟨i, hi⟩ = P.s1 ⟨i, hi⟩ := by simp [normProg6, h5]
      have hs2 : (normProg6 P).s2 ⟨i, hi⟩ = P.s2 ⟨i, hi⟩ := by simp [normProg6, h5]
      rw [ho, hs1, hs2, evalSrc_congr (P.wf ⟨i, hi⟩).1 hcongr, evalSrc_congr (P.wf ⟨i, hi⟩).2 hcongr]

def GateNorm (P : Prog 6) : Prop :=
  ∀ g : Fin 5,
    let i : Fin 6 := ⟨g.val, by omega⟩
    (∃ a b, P.s1 i = .row a ∧ P.s2 i = .col b) ∨
    (∃ b, ((∃ a, P.s1 i = .row a) ∨ (∃ c, P.s1 i = .col c)) ∧ P.s2 i = .prev b ∧ b < g.val) ∨
    (∃ a b, P.s1 i = .prev a ∧ P.s2 i = .prev b ∧ a < b ∧ b < g.val)

lemma gateNorm_of_normProg6 (P : Prog 6) (hmin : MinimalT P) : GateNorm (normProg6 P) := by
  intro g
  let i : Fin 6 := ⟨g.val, by omega⟩
  have hwf := P.wf i
  have h5 : i.val < 5 := g.isLt
  have hns : (normProg6 P).s1 i = normGateS1 (P.s1 i) (P.s2 i) ∧
      (normProg6 P).s2 i = normGateS2 (P.s1 i) (P.s2 i) := by
    simp [normProg6, h5]
  dsimp only
  change (∃ a b, (normProg6 P).s1 i = .row a ∧ (normProg6 P).s2 i = .col b) ∨
    (∃ b, ((∃ a, (normProg6 P).s1 i = .row a) ∨ (∃ c, (normProg6 P).s1 i = .col c)) ∧ (normProg6 P).s2 i = .prev b ∧ b < g.val) ∨
    (∃ a b, (normProg6 P).s1 i = .prev a ∧ (normProg6 P).s2 i = .prev b ∧ a < b ∧ b < g.val)
  rw [hns.1, hns.2]
  cases hs1 : P.s1 i <;> cases hs2 : P.s2 i
  · exact False.elim (minimal_no_row_row hmin i _ _ ⟨hs1, hs2⟩)
  · left; exact ⟨_, _, rfl, rfl⟩
  · right; left; exact ⟨_, Or.inl ⟨_, rfl⟩, rfl, by rw [hs2] at hwf; exact hwf.2⟩
  · left; exact ⟨_, _, rfl, rfl⟩
  · exact False.elim (minimal_no_col_col hmin i _ _ ⟨hs1, hs2⟩)
  · right; left; exact ⟨_, Or.inr ⟨_, rfl⟩, rfl, by rw [hs2] at hwf; exact hwf.2⟩
  · right; left; exact ⟨_, Or.inl ⟨_, rfl⟩, rfl, by rw [hs1] at hwf; exact hwf.1⟩
  · right; left; exact ⟨_, Or.inr ⟨_, rfl⟩, rfl, by rw [hs1] at hwf; exact hwf.1⟩
  · rename_i a b
    have ha : a < g.val := by rw [hs1] at hwf; exact hwf.1
    have hb : b < g.val := by rw [hs2] at hwf; exact hwf.2
    have hne : a ≠ b := fun he => minimal_no_self hmin i a ⟨hs1, by rw [hs2, he]⟩
    right; right
    unfold normGateS1 normGateS2 needSwapSrc
    by_cases hba : b < a
    · simp only [hba, decide_true, ↓reduceIte]; exact ⟨b, a, rfl, rfl, hba, ha⟩
    · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨a, b, rfl, rfl, by omega, hb⟩

def pairOfIdx (idx : Nat) : Nat × Nat :=
  match idx with
  | 0 => (5, 5)
  | 1 => (5, 0)
  | 2 => (5, 1)
  | 3 => (0, 1)
  | 4 => (5, 2)
  | 5 => (0, 2)
  | _ => (1, 2)

def mkT5 (g1 : Fin 2) (g2 : Fin 4) (g3 g4 : Fin 7) : Fin 5 → Nat × Nat
  | ⟨0, _⟩ => (5, 5)
  | ⟨1, _⟩ => pairOfIdx g1.val
  | ⟨2, _⟩ => pairOfIdx g2.val
  | ⟨3, _⟩ => pairOfIdx g3.val
  | ⟨4, _⟩ => pairOfIdx g4.val

def idxOfPair (p : Nat × Nat) : Nat :=
  if p = (5, 5) then 0
  else if p = (5, 0) then 1
  else if p = (5, 1) then 2
  else if p = (0, 1) then 3
  else if p = (5, 2) then 4
  else if p = (0, 2) then 5
  else 6

def topoOf (P : Prog 6) (g : Fin 5) : Nat × Nat :=
  (srcCode (P.s1 ⟨g.val, by omega⟩), srcCode (P.s2 ⟨g.val, by omega⟩))

def markConeT5 (t : Fin 5 → Nat × Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, m => m
  | i + 1, m =>
    let m' :=
      if m i then
        if h : i < 5 then
          let p := t ⟨i, h⟩
          let m1 := if p.1 < 5 then fun x => m x || decide (x = p.1) else m
          if p.2 < 5 then fun x => m1 x || decide (x = p.2) else m1
        else m
      else m
    markConeT5 t i m'

def coneLenT5 (t : Fin 5 → Nat × Nat) (g : Nat) : Nat :=
  ((List.range 5).filter (markConeT5 t 5 (fun x => decide (x = g)))).length

def noAbsorbT5 (t : Fin 5 → Nat × Nat) : Bool :=
  (List.finRange 5).all fun i =>
    let p := t i
    if h : p.1 < 5 ∧ p.2 < 5 then
      let q := t ⟨p.2, h.2⟩
      !(decide (q.1 = p.1) || decide (q.2 = p.1))
    else true

def noTwin34T5 (t : Fin 5 → Nat × Nat) : Bool :=
  let p3 := t ⟨3, by omega⟩
  let p4 := t ⟨4, by omega⟩
  if p3.1 < 5 ∧ p3.2 < 5 then !(decide (p3 = p4)) else true

def perms12 (pi : Fin 12) : Fin 5 → Nat :=
  match pi.val with
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![0, 1, 2, 4, 3]
  | 2 => ![0, 2, 1, 3, 4]
  | 3 => ![0, 2, 1, 4, 3]
  | 4 => ![1, 0, 2, 3, 4]
  | 5 => ![1, 0, 2, 4, 3]
  | 6 => ![1, 2, 0, 3, 4]
  | 7 => ![1, 2, 0, 4, 3]
  | 8 => ![2, 0, 1, 3, 4]
  | 9 => ![2, 0, 1, 4, 3]
  | 10 => ![2, 1, 0, 3, 4]
  | _ => ![2, 1, 0, 4, 3]

def invs12 (pi : Fin 12) : Fin 5 → Nat :=
  match pi.val with
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![0, 1, 2, 4, 3]
  | 2 => ![0, 2, 1, 3, 4]
  | 3 => ![0, 2, 1, 4, 3]
  | 4 => ![1, 0, 2, 3, 4]
  | 5 => ![1, 0, 2, 4, 3]
  | 6 => ![2, 0, 1, 3, 4]
  | 7 => ![2, 0, 1, 4, 3]
  | 8 => ![1, 2, 0, 3, 4]
  | 9 => ![1, 2, 0, 4, 3]
  | 10 => ![2, 1, 0, 3, 4]
  | _ => ![2, 1, 0, 4, 3]

def normPair (a b : Nat) : Nat × Nat :=
  if a = 5 then (5, b)
  else if b = 5 then (5, a)
  else if a < b then (a, b) else (b, a)

def topos9 (ti : Fin 9) : Fin 5 → Nat × Nat :=
  match ti.val with
  | 0 => ![(5, 5), (5, 5), (5, 0), (5, 2), (1, 2)]
  | 1 => ![(5, 5), (5, 5), (5, 0), (0, 1), (1, 2)]
  | 2 => ![(5, 5), (5, 5), (0, 1), (5, 2), (5, 2)]
  | 3 => ![(5, 5), (5, 5), (0, 1), (5, 2), (0, 1)]
  | 4 => ![(5, 5), (5, 0), (5, 0), (5, 1), (1, 2)]
  | 5 => ![(5, 5), (5, 0), (5, 1), (5, 1), (5, 2)]
  | 6 => ![(5, 5), (5, 0), (5, 1), (5, 1), (0, 2)]
  | 7 => ![(5, 5), (5, 0), (5, 1), (5, 2), (5, 2)]
  | _ => ![(5, 5), (5, 0), (5, 1), (5, 2), (0, 2)]

def permValidOn (pi : Fin 12) (t : Fin 5 → Nat × Nat) : Bool :=
  (List.finRange 5).all fun ni =>
    let oi := perms12 pi ni
    if h : oi < 5 then
      let p := t ⟨oi, h⟩
      let na := if ha : p.1 < 5 then invs12 pi ⟨p.1, ha⟩ else 5
      let nb := if hb : p.2 < 5 then invs12 pi ⟨p.2, hb⟩ else 5
      (na = 5 || na < ni.val) && (nb = 5 || nb < ni.val)
    else false

def permMatches (pi : Fin 12) (t : Fin 5 → Nat × Nat) (ti : Fin 9) : Bool :=
  permValidOn pi t &&
  (List.finRange 5).all fun ni =>
    let oi := perms12 pi ni
    if h : oi < 5 then
      let p := t ⟨oi, h⟩
      let na := if ha : p.1 < 5 then invs12 pi ⟨p.1, ha⟩ else 5
      let nb := if hb : p.2 < 5 then invs12 pi ⟨p.2, hb⟩ else 5
      decide (normPair na nb = topos9 ti ni)
    else false

def survT5 (t : Fin 5 → Nat × Nat) : Bool :=
  noAbsorbT5 t && noTwin34T5 t &&
  decide (3 ≤ coneLenT5 t 3) && decide (3 ≤ coneLenT5 t 4) &&
  (decide (coneLenT5 t 3 = 4) || decide (coneLenT5 t 4 = 4))

def coveredT5 (t : Fin 5 → Nat × Nat) : Bool :=
  (List.finRange 12).any fun pi =>
    (List.finRange 9).any fun ti => permMatches pi t ti

lemma canon_all_392 :
    ∀ (g1 : Fin 2) (g2 : Fin 4) (g3 g4 : Fin 7),
      survT5 (mkT5 g1 g2 g3 g4) = true → coveredT5 (mkT5 g1 g2 g3 g4) = true := by
  decide

lemma perms12_props :
    ∀ (pi : Fin 12) (i : Fin 5),
      perms12 pi i < 5 ∧ invs12 pi i < 5 ∧
      (∀ h : invs12 pi i < 5, perms12 pi ⟨invs12 pi i, h⟩ = i.val) ∧
      (perms12 pi ⟨3, by omega⟩ = 3 ∧ perms12 pi ⟨4, by omega⟩ = 4 ∨
       perms12 pi ⟨3, by omega⟩ = 4 ∧ perms12 pi ⟨4, by omega⟩ = 3) := by
  decide

lemma minimal_no_twin34 (P : Prog 6) (hmin : MinimalT P)
    (hs1 : P.s1 ⟨5, by omega⟩ = .prev 3) (hs2 : P.s2 ⟨5, by omega⟩ = .prev 4)
    (a b : Nat) (h31 : P.s1 ⟨3, by omega⟩ = .prev a) (h32 : P.s2 ⟨3, by omega⟩ = .prev b)
    (h41 : P.s1 ⟨4, by omega⟩ = .prev a) (h42 : P.s2 ⟨4, by omega⟩ = .prev b) : False := by
  have heq3 : ∀ u v, val P 3 u v = bop (P.op ⟨3, by omega⟩) (val P a u v) (val P b u v) := by
    intro u v; rw [val_eq P ⟨3, by omega⟩ u v, h31, h32]; rfl
  have heq4 : ∀ u v, val P 4 u v = bop (P.op ⟨4, by omega⟩) (val P a u v) (val P b u v) := by
    intro u v; rw [val_eq P ⟨4, by omega⟩ u v, h41, h42]; rfl
  have heq5 : ∀ u v, val P 5 u v = bop (P.op ⟨5, by omega⟩)
      (bop (P.op ⟨3, by omega⟩) (val P a u v) (val P b u v))
      (bop (P.op ⟨4, by omega⟩) (val P a u v) (val P b u v)) := by
    intro u v
    rw [val_eq P ⟨5, by omega⟩ u v, hs1, hs2]
    simp only [evalSrc, heq3, heq4]
  cases ho3 : P.op ⟨3, by omega⟩ <;> cases ho4 : P.op ⟨4, by omega⟩ <;> cases ho5 : P.op ⟨5, by omega⟩
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 4) (show 4 < 5 by omega)
    intro u v; show val P 4 u v = val P 5 u v; rw [heq4, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 4) (show 4 < 5 by omega)
    intro u v; show val P 4 u v = val P 5 u v; rw [heq4, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl
  · apply minimal_no_equiv hmin 5 (by decide) (.prev 3) (show 3 < 5 by omega)
    intro u v; show val P 3 u v = val P 5 u v; rw [heq3, heq5, ho3, ho4, ho5]
    cases val P a u v <;> cases val P b u v <;> rfl

lemma markCone_eq_markConeT5 (P : Prog 6) :
    ∀ n, n ≤ 5 → ∀ m, markCone P n m = markConeT5 (topoOf P) n m := by
  intro n
  induction n with
  | zero => intro _ m; rfl
  | succ n' ih =>
    intro hn m
    unfold markCone markConeT5
    rw [ih (by omega)]
    congr 1
    have hn5 : n' < 5 := by omega
    have hn6 : n' < 6 := by omega
    by_cases h1 : m n' = true
    · simp only [h1, ↓reduceIte, hn5, hn6, dite_true]
      have hwf := P.wf ⟨n', hn6⟩
      have hstep : ∀ (s1 s2 : Src), srcLt n' s1 → srcLt n' s2 →
          (let m1 := match s1 with | .prev j => fun x => m x || decide (x = j) | _ => m
           match s2 with | .prev j => fun x => m1 x || decide (x = j) | _ => m1) =
          (let p := (srcCode s1, srcCode s2)
           let m1 := if p.1 < 5 then fun x => m x || decide (x = p.1) else m
           if p.2 < 5 then fun x => m1 x || decide (x = p.2) else m1) := by
        intro s1 s2 hs1 hs2
        cases s1 with
        | row _ =>
          cases s2 with
          | row _ => simp [srcCode]
          | col _ => simp [srcCode]
          | prev j2 => have : j2 < 5 := Nat.lt_trans hs2 hn5; simp [srcCode, this]; rfl
        | col _ =>
          cases s2 with
          | row _ => simp [srcCode]
          | col _ => simp [srcCode]
          | prev j2 => have : j2 < 5 := Nat.lt_trans hs2 hn5; simp [srcCode, this]; rfl
        | prev j1 =>
          have hj1 : j1 < 5 := Nat.lt_trans hs1 hn5
          cases s2 with
          | row _ => simp [srcCode, hj1]; rfl
          | col _ => simp [srcCode, hj1]; rfl
          | prev j2 => have hj2 : j2 < 5 := Nat.lt_trans hs2 hn5; simp [srcCode, hj1, hj2]; rfl
      exact hstep _ _ hwf.1 hwf.2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]

lemma coneNodes_eq_coneLenT5 (P : Prog 6) (g : Nat) (hg : g < 5) :
    (coneNodes P g).length = coneLenT5 (topoOf P) g := by
  have h5 : markCone P 6 (fun x => decide (x = g)) = markCone P 5 (fun x => decide (x = g)) := by
    have hne : decide (5 = g) = false := by simp; omega
    change markCone P 5 (if decide (5 = g) = true then _ else fun x => decide (x = g)) = _
    simp [hne]
  have hf5 : markCone P 5 (fun x => decide (x = g)) 5 = false := by
    rw [markCone_eq_above P 5 _ 5 (Nat.le_refl 5)]
    simp; omega
  unfold coneNodes coneMask coneLenT5
  rw [h5, List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, hf5, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  rw [markCone_eq_markConeT5 P 5 (Nat.le_refl 5)]

lemma op34_ne_op5 (P : Prog 6) (hmin : MinimalT P)
    (hs1 : P.s1 ⟨5, by omega⟩ = .prev 3) (hs2 : P.s2 ⟨5, by omega⟩ = .prev 4)
    (g : Fin 5) (hg : g.val = 3 ∨ g.val = 4)
    (hbase : (∃ a, P.s1 ⟨g.val, by omega⟩ = .row a) ∨ (∃ b, P.s1 ⟨g.val, by omega⟩ = .col b)) :
    P.op ⟨g.val, by omega⟩ ≠ P.op ⟨5, by omega⟩ := by
  intro heq
  have hg_lt5 : g.val < 5 := g.isLt
  have hlast_eq : ∀ u v, bop (P.op ⟨5, by omega⟩) (val P 3 u v) (val P 4 u v) = targetVal u v := by
    intro u v
    rw [← hmin.2.1 u v, val_eq P ⟨5, by omega⟩ u v, hs1, hs2]; rfl
  cases ho5 : P.op ⟨5, by omega⟩
  · have hog : P.op ⟨g.val, by omega⟩ = false := heq.trans ho5
    have hle_g : LeFn (val P g.val) targetVal := by
      intro u v ht
      rw [← hlast_eq u v, ho5]
      rcases hg with h3 | h4
      · rw [h3] at ht; simp [bop, ht]
      · rw [h4] at ht; simp [bop, ht]
    have hle_s1 : LeFn (evalSrc (val P) (P.s1 ⟨g.val, by omega⟩)) targetVal := by
      intro u v ht
      apply hle_g u v
      rw [val_eq P ⟨g.val, by omega⟩ u v, hog]; simp [bop, ht]
    have hs1_zero : ∀ u v, evalSrc (val P) (P.s1 ⟨g.val, by omega⟩) u v = false := by
      rcases hbase with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha] at hle_s1 ⊢; intro u v; exact stripe_le_target_false_row a hle_s1 u
      · rw [hb] at hle_s1 ⊢; intro u v; exact stripe_le_target_false_col b hle_s1 v
    apply minimal_no_equiv hmin g.val (by omega) (P.s2 ⟨g.val, by omega⟩) (P.wf ⟨g.val, by omega⟩).2
    intro u v
    rw [val_eq P ⟨g.val, by omega⟩ u v, hog, hs1_zero u v]; rfl
  · have hog : P.op ⟨g.val, by omega⟩ = true := heq.trans ho5
    have hge_g : LeFn targetVal (val P g.val) := by
      intro u v ht
      have h5t := hlast_eq u v
      rw [ho5] at h5t
      have hand : (val P 3 u v && val P 4 u v) = true := h5t.trans ht
      rcases hg with h3 | h4
      · rw [h3]; exact (Bool.and_eq_true _ _).mp hand |>.1
      · rw [h4]; exact (Bool.and_eq_true _ _).mp hand |>.2
    have hge_s1 : LeFn targetVal (evalSrc (val P) (P.s1 ⟨g.val, by omega⟩)) := by
      intro u v ht
      have hg_t := hge_g u v ht
      rw [val_eq P ⟨g.val, by omega⟩ u v, hog] at hg_t
      exact (Bool.and_eq_true _ _).mp hg_t |>.1
    have hs1_one : ∀ u v, evalSrc (val P) (P.s1 ⟨g.val, by omega⟩) u v = true := by
      rcases hbase with ⟨a, ha⟩ | ⟨b, hb⟩
      · rw [ha] at hge_s1 ⊢; intro u v; exact target_le_stripe_true_row a hge_s1 u
      · rw [hb] at hge_s1 ⊢; intro u v; exact target_le_stripe_true_col b hge_s1 v
    apply minimal_no_equiv hmin g.val (by omega) (P.s2 ⟨g.val, by omega⟩) (P.wf ⟨g.val, by omega⟩).2
    intro u v
    rw [val_eq P ⟨g.val, by omega⟩ u v, hog, hs1_one u v]; rfl

def vOp (g : Nat) : Nat := 1 + g
def vSide (g : Nat) : Nat := 7 + g
def vRow (g u : Nat) : Nat := 12 + 5 * g + u
def vCol (g v : Nat) : Nat := 37 + 5 * g + v
def vVal (g u v : Nat) : Nat := 62 + 25 * g + 5 * u + v
def vBVal (g u v : Nat) : Nat := 187 + 25 * g + 5 * u + v

def lp (v : Nat) : Nat := 2 * v
def ln (v : Nat) : Nat := 2 * v + 1

def encGate (g ia ib : Nat) : List (List Nat) :=
  let og := vOp g
  let bvalClauses :=
    if ia = 5 ∧ ib < 5 then
      let sd := vSide g
      (List.range 5).flatMap fun u =>
        (List.range 5).flatMap fun v =>
          let bv := vBVal g u v
          let ru := vRow g u
          let cv := vCol g v
          [[lp sd, ln bv, lp ru],
           [lp sd, lp bv, ln ru],
           [ln sd, ln bv, lp cv],
           [ln sd, lp bv, ln cv]]
    else []
  let gateClauses :=
    (List.range 5).flatMap fun u =>
      (List.range 5).flatMap fun v =>
        let a := if ia = 5 then (if ib = 5 then vRow g u else vBVal g u v) else vVal ia u v
        let b := if ib = 5 then vCol g v else vVal ib u v
        let out := vVal g u v
        [[lp og, ln a, lp out],
         [lp og, ln b, lp out],
         [lp og, ln out, lp a, lp b],
         [ln og, ln out, lp a],
         [ln og, ln out, lp b],
         [ln og, ln a, ln b, lp out]]
  bvalClauses ++ gateClauses

def encTopo (target : Nat) (t5 : Fin 5 → Nat × Nat) : List (List Nat) :=
  let gClauses :=
    (List.finRange 5).flatMap fun g =>
      encGate g.val (t5 g).1 (t5 g).2
  let o5 := vOp 5
  let lastClauses :=
    (List.range 5).flatMap fun u =>
      (List.range 5).flatMap fun v =>
        let a := vVal 3 u v
        let b := vVal 4 u v
        if Nat.testBit target (5 * u + v) then
          [[lp o5, lp a, lp b], [ln o5, lp a], [ln o5, lp b]]
        else
          [[lp o5, ln a], [lp o5, ln b], [ln o5, ln a, ln b]]
  let pruneClauses :=
    (if (t5 ⟨3, by omega⟩).1 = 5 then [[lp (vOp 3), lp o5], [ln (vOp 3), ln o5]] else []) ++
    (if (t5 ⟨4, by omega⟩).1 = 5 then [[lp (vOp 4), lp o5], [ln (vOp 4), ln o5]] else [])
  gClauses ++ lastClauses ++ pruneClauses

def srcRowAt (s : Src) (u : Fin 5) : Bool :=
  match s with
  | .row a => a u
  | _ => false

def srcColAt (s : Src) (v : Fin 5) : Bool :=
  match s with
  | .col b => b v
  | _ => false

def srcIsCol : Src → Bool
  | .col _ => true
  | _ => false

def mkAssign (P : Prog 6) (x : Nat) : Bool :=
  if h1 : 1 ≤ x ∧ x ≤ 6 then
    P.op ⟨x - 1, by omega⟩
  else if h2 : 7 ≤ x ∧ x ≤ 11 then
    srcIsCol (P.s1 ⟨x - 7, by omega⟩)
  else if h3 : 12 ≤ x ∧ x ≤ 36 then
    let d := x - 12
    srcRowAt (P.s1 ⟨d / 5, by omega⟩) ⟨d % 5, by omega⟩
  else if h4 : 37 ≤ x ∧ x ≤ 61 then
    let d := x - 37
    let i : Fin 6 := ⟨d / 5, by omega⟩
    let v : Fin 5 := ⟨d % 5, by omega⟩
    match P.s2 i with
    | .col b => b v
    | _ => srcColAt (P.s1 i) v
  else if h5 : 62 ≤ x ∧ x ≤ 186 then
    let d := x - 62
    val P (d / 25) ⟨(d % 25) / 5, by omega⟩ ⟨d % 5, by omega⟩
  else if h6 : 187 ≤ x ∧ x ≤ 311 then
    let d := x - 187
    evalSrc (val P) (P.s1 ⟨d / 25, by omega⟩) ⟨(d % 25) / 5, by omega⟩ ⟨d % 5, by omega⟩
  else false

lemma litVal_lp (a : Nat → Bool) (v : Nat) : litVal a (lp v) = a v := by
  unfold litVal lp
  have h1 : (2 * v) / 2 = v := by omega
  have h2 : (2 * v) % 2 = 0 := by omega
  rw [h1, h2]; cases a v <;> rfl

lemma litVal_ln (a : Nat → Bool) (v : Nat) : litVal a (ln v) = !(a v) := by
  unfold litVal ln
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  rw [h1, h2]; cases a v <;> rfl

lemma mkAssign_vOp (P : Prog 6) (g : Fin 6) : mkAssign P (vOp g.val) = P.op g := by
  unfold mkAssign vOp
  have h1 : 1 ≤ 1 + g.val ∧ 1 + g.val ≤ 6 := by omega
  rw [dif_pos h1]
  congr 1; ext; dsimp; omega

lemma mkAssign_vSide (P : Prog 6) (g : Fin 5) :
    mkAssign P (vSide g.val) = srcIsCol (P.s1 ⟨g.val, by omega⟩) := by
  unfold mkAssign vSide
  have h1 : ¬ (1 ≤ 7 + g.val ∧ 7 + g.val ≤ 6) := by omega
  have h2 : 7 ≤ 7 + g.val ∧ 7 + g.val ≤ 11 := by omega
  rw [dif_neg h1, dif_pos h2]
  have : 7 + g.val - 7 = g.val := by omega
  simp [this]

lemma mkAssign_vRow (P : Prog 6) (g u : Fin 5) :
    mkAssign P (vRow g.val u.val) = srcRowAt (P.s1 ⟨g.val, by omega⟩) u := by
  unfold mkAssign vRow
  have h1 : ¬ (1 ≤ 12 + 5 * g.val + u.val ∧ 12 + 5 * g.val + u.val ≤ 6) := by omega
  have h2 : ¬ (7 ≤ 12 + 5 * g.val + u.val ∧ 12 + 5 * g.val + u.val ≤ 11) := by omega
  have h3 : 12 ≤ 12 + 5 * g.val + u.val ∧ 12 + 5 * g.val + u.val ≤ 36 := by omega
  rw [dif_neg h1, dif_neg h2, dif_pos h3]
  have hd : (12 + 5 * g.val + u.val - 12) / 5 = g.val := by omega
  have hm : (12 + 5 * g.val + u.val - 12) % 5 = u.val := by omega
  have hu : (⟨(12 + 5 * g.val + u.val - 12) % 5, by omega⟩ : Fin 5) = u := by ext; exact hm
  simp only [hd, hu]

lemma mkAssign_vCol (P : Prog 6) (g v : Fin 5) :
    mkAssign P (vCol g.val v.val) =
      match P.s2 ⟨g.val, by omega⟩ with
      | .col b => b v
      | _ => srcColAt (P.s1 ⟨g.val, by omega⟩) v := by
  unfold mkAssign vCol
  have h1 : ¬ (1 ≤ 37 + 5 * g.val + v.val ∧ 37 + 5 * g.val + v.val ≤ 6) := by omega
  have h2 : ¬ (7 ≤ 37 + 5 * g.val + v.val ∧ 37 + 5 * g.val + v.val ≤ 11) := by omega
  have h3 : ¬ (12 ≤ 37 + 5 * g.val + v.val ∧ 37 + 5 * g.val + v.val ≤ 36) := by omega
  have h4 : 37 ≤ 37 + 5 * g.val + v.val ∧ 37 + 5 * g.val + v.val ≤ 61 := by omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
  have hd : (37 + 5 * g.val + v.val - 37) / 5 = g.val := by omega
  have hm : (37 + 5 * g.val + v.val - 37) % 5 = v.val := by omega
  have hv : (⟨(37 + 5 * g.val + v.val - 37) % 5, by omega⟩ : Fin 5) = v := by ext; exact hm
  simp only [hd, hv]

lemma mkAssign_vVal (P : Prog 6) (g u v : Fin 5) :
    mkAssign P (vVal g.val u.val v.val) = val P g.val u v := by
  unfold mkAssign vVal
  have h1 : ¬ (1 ≤ 62 + 25 * g.val + 5 * u.val + v.val ∧ 62 + 25 * g.val + 5 * u.val + v.val ≤ 6) := by omega
  have h2 : ¬ (7 ≤ 62 + 25 * g.val + 5 * u.val + v.val ∧ 62 + 25 * g.val + 5 * u.val + v.val ≤ 11) := by omega
  have h3 : ¬ (12 ≤ 62 + 25 * g.val + 5 * u.val + v.val ∧ 62 + 25 * g.val + 5 * u.val + v.val ≤ 36) := by omega
  have h4 : ¬ (37 ≤ 62 + 25 * g.val + 5 * u.val + v.val ∧ 62 + 25 * g.val + 5 * u.val + v.val ≤ 61) := by omega
  have h5 : 62 ≤ 62 + 25 * g.val + 5 * u.val + v.val ∧ 62 + 25 * g.val + 5 * u.val + v.val ≤ 186 := by omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
  have hg : (62 + 25 * g.val + 5 * u.val + v.val - 62) / 25 = g.val := by omega
  have hu : ((62 + 25 * g.val + 5 * u.val + v.val - 62) % 25) / 5 = u.val := by omega
  have hv : (62 + 25 * g.val + 5 * u.val + v.val - 62) % 5 = v.val := by omega
  have hu' : (⟨((62 + 25 * g.val + 5 * u.val + v.val - 62) % 25) / 5, by omega⟩ : Fin 5) = u := by ext; exact hu
  have hv' : (⟨(62 + 25 * g.val + 5 * u.val + v.val - 62) % 5, by omega⟩ : Fin 5) = v := by ext; exact hv
  simp only [hg, hu', hv']

lemma mkAssign_vBVal (P : Prog 6) (g u v : Fin 5) :
    mkAssign P (vBVal g.val u.val v.val) = evalSrc (val P) (P.s1 ⟨g.val, by omega⟩) u v := by
  unfold mkAssign vBVal
  have h1 : ¬ (1 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 6) := by omega
  have h2 : ¬ (7 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 11) := by omega
  have h3 : ¬ (12 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 36) := by omega
  have h4 : ¬ (37 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 61) := by omega
  have h5 : ¬ (62 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 186) := by omega
  have h6 : 187 ≤ 187 + 25 * g.val + 5 * u.val + v.val ∧ 187 + 25 * g.val + 5 * u.val + v.val ≤ 311 := by omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6]
  have hg : (187 + 25 * g.val + 5 * u.val + v.val - 187) / 25 = g.val := by omega
  have hu : ((187 + 25 * g.val + 5 * u.val + v.val - 187) % 25) / 5 = u.val := by omega
  have hv : (187 + 25 * g.val + 5 * u.val + v.val - 187) % 5 = v.val := by omega
  have hu' : (⟨((187 + 25 * g.val + 5 * u.val + v.val - 187) % 25) / 5, by omega⟩ : Fin 5) = u := by ext; exact hu
  have hv' : (⟨(187 + 25 * g.val + 5 * u.val + v.val - 187) % 5, by omega⟩ : Fin 5) = v := by ext; exact hv
  simp only [hg, hu', hv']

lemma gate_clauses_sat (a : Nat → Bool) (og va vb vo : Nat)
    (heq : a vo = bop (a og) (a va) (a vb)) :
    ∀ c ∈ [[lp og, ln va, lp vo], [lp og, ln vb, lp vo], [lp og, ln vo, lp va, lp vb],
           [ln og, ln vo, lp va], [ln og, ln vo, lp vb], [ln og, ln va, ln vb, lp vo]],
      ClauseSat a c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, litVal_lp, litVal_ln, heq] <;>
    cases a og <;> cases a va <;> cases a vb <;> simp [bop]

lemma encTopo_sat (P : Prog 6) (hmin : MinimalT P) (hgn : GateNorm P)
    (hs1 : P.s1 ⟨5, by omega⟩ = .prev 3) (hs2 : P.s2 ⟨5, by omega⟩ = .prev 4)
    (t5 : Fin 5 → Nat × Nat) (htopo : topoOf P = t5) :
    FormulaSat (encTopo 30905409 t5) := by
  refine ⟨mkAssign P, ?_⟩
  intro c hc
  unfold encTopo at hc
  simp only [List.mem_append] at hc
  rcases hc with (hcG | hcL) | hcP
  · rw [List.mem_flatMap] at hcG
    obtain ⟨g, _, hcg⟩ := hcG
    have htp : (t5 g).1 = srcCode (P.s1 ⟨g.val, by omega⟩) ∧
        (t5 g).2 = srcCode (P.s2 ⟨g.val, by omega⟩) := by
      rw [← htopo]; exact ⟨rfl, rfl⟩
    unfold encGate at hcg
    rcases List.mem_append.mp hcg with hbv | hgc
    · split_ifs at hbv with hcond
      · rw [List.mem_flatMap] at hbv
        obtain ⟨u, hu, hbv⟩ := hbv
        rw [List.mem_flatMap] at hbv
        obtain ⟨v, hv, hbv⟩ := hbv
        have hu5 : u < 5 := List.mem_range.mp hu
        have hv5 : v < 5 := List.mem_range.mp hv
        let uf : Fin 5 := ⟨u, hu5⟩
        let vf : Fin 5 := ⟨v, hv5⟩
        have hsd : mkAssign P (vSide g.val) = srcIsCol (P.s1 ⟨g.val, by omega⟩) := mkAssign_vSide P g
        have hbv_eq : mkAssign P (vBVal g.val u v) = evalSrc (val P) (P.s1 ⟨g.val, by omega⟩) uf vf :=
          mkAssign_vBVal P g uf vf
        have hru : mkAssign P (vRow g.val u) = srcRowAt (P.s1 ⟨g.val, by omega⟩) uf :=
          mkAssign_vRow P g uf
        have hcv : mkAssign P (vCol g.val v) =
            (match P.s2 ⟨g.val, by omega⟩ with | .col b => b vf | _ => srcColAt (P.s1 ⟨g.val, by omega⟩) vf) :=
          mkAssign_vCol P g vf
        have hnorm := hgn g
        rcases hnorm with ⟨a, b, h1, h2⟩ | ⟨b, h1, h2, _⟩ | ⟨a, b, h1, h2, _, _⟩
        · rw [h2] at htp; simp [srcCode] at htp; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbv
          rcases h1 with ⟨a, h1⟩ | ⟨b', h1⟩
          · rcases hbv with rfl | rfl | rfl | rfl <;>
              simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
                exists_eq_left, litVal_lp, litVal_ln, hsd, hbv_eq, hru, hcv, h1, h2, srcIsCol,
                evalSrc, srcRowAt, srcColAt] <;>
              cases a uf <;> simp
          · rcases hbv with rfl | rfl | rfl | rfl <;>
              simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
                exists_eq_left, litVal_lp, litVal_ln, hsd, hbv_eq, hru, hcv, h1, h2, srcIsCol,
                evalSrc, srcRowAt, srcColAt] <;>
              cases b' vf <;> simp
        · rw [h1] at htp; simp [srcCode] at htp; have := (P.wf ⟨g.val, by omega⟩).1; rw [h1] at this; omega
      · cases hbv
    · rw [List.mem_flatMap] at hgc
      obtain ⟨u, hu, hgc⟩ := hgc
      rw [List.mem_flatMap] at hgc
      obtain ⟨v, hv, hgc⟩ := hgc
      have hu5 : u < 5 := List.mem_range.mp hu
      have hv5 : v < 5 := List.mem_range.mp hv
      let uf : Fin 5 := ⟨u, hu5⟩
      let vf : Fin 5 := ⟨v, hv5⟩
      apply gate_clauses_sat (mkAssign P) _ _ _ _ _ c hgc
      have hvv : mkAssign P (vVal g.val u v) = val P g.val uf vf := mkAssign_vVal P g uf vf
      rw [hvv, mkAssign_vOp P ⟨g.val, by omega⟩, val_eq P ⟨g.val, by omega⟩ uf vf]
      congr 1
      · rcases hgn g with ⟨a, b, h1, h2⟩ | ⟨b, h1, h2, hb⟩ | ⟨a, b, h1, h2, hab, hb⟩
        · have ht1 : (t5 g).1 = 5 := by rw [htp.1, h1]; rfl
          have ht2 : (t5 g).2 = 5 := by rw [htp.2, h2]; rfl
          simp only [ht1, ht2, ↓reduceIte]
          have hru : mkAssign P (vRow g.val u) = srcRowAt (P.s1 ⟨g.val, by omega⟩) uf := mkAssign_vRow P g uf
          rw [hru, h1]; rfl
        · have ht1 : (t5 g).1 = 5 := by
            rw [htp.1]; rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> rfl
          have ht2 : (t5 g).2 = b := by rw [htp.2, h2]; rfl
          have hb5 : ¬ (b = 5) := by omega
          simp only [ht1, ht2, hb5, ↓reduceIte]
          exact (mkAssign_vBVal P g uf vf).symm
        · have ht1 : (t5 g).1 = a := by rw [htp.1, h1]; rfl
          have ha5 : ¬ (a = 5) := by omega
          simp only [ht1, ha5, ↓reduceIte]
          have hva : mkAssign P (vVal a u v) = val P a uf vf := mkAssign_vVal P ⟨a, by omega⟩ uf vf
          rw [hva, h1]; rfl
      · rcases hgn g with ⟨a, b, h1, h2⟩ | ⟨b, h1, h2, hb⟩ | ⟨a, b, h1, h2, hab, hb⟩
        · have ht2 : (t5 g).2 = 5 := by rw [htp.2, h2]; rfl
          simp only [ht2, ↓reduceIte]
          have hcv : mkAssign P (vCol g.val v) =
              (match P.s2 ⟨g.val, by omega⟩ with | .col b => b vf | _ => srcColAt (P.s1 ⟨g.val, by omega⟩) vf) :=
            mkAssign_vCol P g vf
          rw [hcv, h2]; rfl
        · have ht2 : (t5 g).2 = b := by rw [htp.2, h2]; rfl
          have hb5 : ¬ (b = 5) := by omega
          simp only [ht2, hb5, ↓reduceIte]
          have hvb : mkAssign P (vVal b u v) = val P b uf vf := mkAssign_vVal P ⟨b, by omega⟩ uf vf
          rw [hvb, h2]; rfl
        · have ht2 : (t5 g).2 = b := by rw [htp.2, h2]; rfl
          have hb5 : ¬ (b = 5) := by omega
          simp only [ht2, hb5, ↓reduceIte]
          have hvb : mkAssign P (vVal b u v) = val P b uf vf := mkAssign_vVal P ⟨b, by omega⟩ uf vf
          rw [hvb, h2]; rfl
  · rw [List.mem_flatMap] at hcL
    obtain ⟨u, hu, hcL⟩ := hcL
    rw [List.mem_flatMap] at hcL
    obtain ⟨v, hv, hcL⟩ := hcL
    have hu5 : u < 5 := List.mem_range.mp hu
    have hv5 : v < 5 := List.mem_range.mp hv
    let uf : Fin 5 := ⟨u, hu5⟩
    let vf : Fin 5 := ⟨v, hv5⟩
    have hlast : bop (P.op ⟨5, by omega⟩) (val P 3 uf vf) (val P 4 uf vf) = targetVal uf vf := by
      rw [← hmin.2.1 uf vf, val_eq P ⟨5, by omega⟩ uf vf, hs1, hs2]; rfl
    have ho5 : mkAssign P (vOp 5) = P.op ⟨5, by omega⟩ := mkAssign_vOp P ⟨5, by omega⟩
    have hv3 : mkAssign P (vVal 3 u v) = val P 3 uf vf := mkAssign_vVal P ⟨3, by omega⟩ uf vf
    have hv4 : mkAssign P (vVal 4 u v) = val P 4 uf vf := mkAssign_vVal P ⟨4, by omega⟩ uf vf
    cases hbit : Nat.testBit 30905409 (5 * u + v)
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcL
      have ht_f : targetVal uf vf = false := hbit
      rw [ht_f] at hlast
      rcases hcL with rfl | rfl | rfl <;>
        simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, litVal_lp, litVal_ln, ho5, hv3, hv4] <;>
        cases h5o : P.op ⟨5, by omega⟩ <;> cases h3v : val P 3 uf vf <;> cases h4v : val P 4 uf vf <;>
        simp_all [bop]
    · simp only [hbit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcL
      have ht_t : targetVal uf vf = true := hbit
      rw [ht_t] at hlast
      rcases hcL with rfl | rfl | rfl <;>
        simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, litVal_lp, litVal_ln, ho5, hv3, hv4] <;>
        cases h5o : P.op ⟨5, by omega⟩ <;> cases h3v : val P 3 uf vf <;> cases h4v : val P 4 uf vf <;>
        simp_all [bop]
  · have hpr : ∀ (g : Fin 5), (g.val = 3 ∨ g.val = 4) →
        (t5 g).1 = 5 →
        c ∈ [[lp (vOp g.val), lp (vOp 5)], [ln (vOp g.val), ln (vOp 5)]] →
        ClauseSat (mkAssign P) c := by
      intro g hg ht5g hcm
      have hbase : (∃ a, P.s1 ⟨g.val, by omega⟩ = .row a) ∨ (∃ b, P.s1 ⟨g.val, by omega⟩ = .col b) := by
        rw [← htopo] at ht5g
        cases hs : P.s1 ⟨g.val, by omega⟩ with
        | row a => exact Or.inl ⟨a, rfl⟩
        | col b => exact Or.inr ⟨b, rfl⟩
        | prev j =>
          have hj : j < g.val := by have := (P.wf ⟨g.val, by omega⟩).1; rw [hs] at this; exact this
          simp [topoOf, hs, srcCode] at ht5g; omega
      have hne := op34_ne_op5 P hmin hs1 hs2 g hg hbase
      have hog := mkAssign_vOp P ⟨g.val, by omega⟩
      have ho5 := mkAssign_vOp P ⟨5, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl <;>
        simp only [ClauseSat, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, litVal_lp, litVal_ln, hog, ho5] <;>
        cases hgo : P.op ⟨g.val, by omega⟩ <;> cases h5o : P.op ⟨5, by omega⟩ <;> simp_all
    rcases hcP with h3 | h4
    · split_ifs at h3 with ht3
      · exact hpr ⟨3, by omega⟩ (Or.inl rfl) ht3 h3
      · cases h3
    · split_ifs at h4 with ht4
      · exact hpr ⟨4, by omega⟩ (Or.inr rfl) ht4 h4
      · cases h4

lemma reduce_to_topos9 (P : Prog 6) (hmin : MinimalT P)
    (hs1 : P.s1 ⟨5, by omega⟩ = .prev 3) (hs2 : P.s2 ⟨5, by omega⟩ = .prev 4)
    (hn1 : P.s1 ⟨4, by omega⟩ ≠ .prev 3) (hn2 : P.s2 ⟨4, by omega⟩ ≠ .prev 3)
    (hc3 : 3 ≤ (coneNodes P 3).length) (hc4 : 3 ≤ (coneNodes P 4).length)
    (hmax : (coneNodes P 3).length = 4 ∨ (coneNodes P 4).length = 4) :
    ∃ ti : Fin 9, FormulaSat (encTopo 30905409 (topos9 ti)) := by
  let Q := normProg6 P
  have hminQ : MinimalT Q :=
    ⟨hmin.1, fun u v => by rw [val_normProg6 P 5 (by omega)]; exact hmin.2.1 u v, hmin.2.2⟩
  have hgnQ : GateNorm Q := gateNorm_of_normProg6 P hmin
  have hQs1 : Q.s1 ⟨5, by omega⟩ = .prev 3 := by
    have : Q.s1 ⟨5, by omega⟩ = P.s1 ⟨5, by omega⟩ := by simp [Q, normProg6]
    exact this.trans hs1
  have hQs2 : Q.s2 ⟨5, by omega⟩ = .prev 4 := by
    have : Q.s2 ⟨5, by omega⟩ = P.s2 ⟨5, by omega⟩ := by simp [Q, normProg6]
    exact this.trans hs2
  have hQ4n3 : Q.s1 ⟨4, by omega⟩ ≠ .prev 3 ∧ Q.s2 ⟨4, by omega⟩ ≠ .prev 3 := by
    have h41 : Q.s1 ⟨4, by omega⟩ = normGateS1 (P.s1 ⟨4, by omega⟩) (P.s2 ⟨4, by omega⟩) := by simp [Q, normProg6]
    have h42 : Q.s2 ⟨4, by omega⟩ = normGateS2 (P.s1 ⟨4, by omega⟩) (P.s2 ⟨4, by omega⟩) := by simp [Q, normProg6]
    rw [h41, h42]; unfold normGateS1 normGateS2
    cases needSwapSrc (P.s1 ⟨4, by omega⟩) (P.s2 ⟨4, by omega⟩)
    · exact ⟨hn1, hn2⟩
    · exact ⟨hn2, hn1⟩
  have hQcone : ∀ g, coneNodes Q g = coneNodes P g := by
    intro g
    unfold coneNodes coneMask
    congr 1; funext x
    have hrec : ∀ n m, markCone Q n m = markCone P n m := by
      intro n
      induction n with
      | zero => intro m; rfl
      | succ n' ih =>
        intro m; unfold markCone; rw [ih]
        congr 1; split_ifs with h1 h2
        · by_cases h5 : n' < 5
          · cases hsw : needSwapSrc (P.s1 ⟨n', h2⟩) (P.s2 ⟨n', h2⟩)
            · have hs1' : Q.s1 ⟨n', h2⟩ = P.s1 ⟨n', h2⟩ := by simp [Q, normProg6, h5, normGateS1, hsw]
              have hs2' : Q.s2 ⟨n', h2⟩ = P.s2 ⟨n', h2⟩ := by simp [Q, normProg6, h5, normGateS2, hsw]
              rw [hs1', hs2']
            · have hs1' : Q.s1 ⟨n', h2⟩ = P.s2 ⟨n', h2⟩ := by simp [Q, normProg6, h5, normGateS1, hsw]
              have hs2' : Q.s2 ⟨n', h2⟩ = P.s1 ⟨n', h2⟩ := by simp [Q, normProg6, h5, normGateS2, hsw]
              rw [hs1', hs2']
              funext y
              cases P.s1 ⟨n', h2⟩ <;> cases P.s2 ⟨n', h2⟩ <;> simp only []
              all_goals (cases m y <;> simp [Bool.or_comm, Bool.or_assoc])
          · have hs1' : Q.s1 ⟨n', h2⟩ = P.s1 ⟨n', h2⟩ := by simp [Q, normProg6, h5]
            have hs2' : Q.s2 ⟨n', h2⟩ = P.s2 ⟨n', h2⟩ := by simp [Q, normProg6, h5]
            rw [hs1', hs2']
        · rfl
        · rfl
    exact congrFun (hrec 6 _) x
  have htQ_mk : ∃ (g1 : Fin 2) (g2 : Fin 4) (g3 g4 : Fin 7), topoOf Q = mkT5 g1 g2 g3 g4 := by
    have hpair : ∀ (g : Fin 5) (lim : Nat), lim ≤ 3 →
        (∀ a b, topoOf Q g = (a, b) → (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b < lim) ∨ (a < b ∧ b < lim)) →
        ∃ idx : Nat, idx < (if lim = 0 then 1 else if lim = 1 then 2 else if lim = 2 then 4 else 7) ∧
          topoOf Q g = pairOfIdx idx := by
      intro g lim hlim3 hlim
      have hp := hlim (topoOf Q g).1 (topoOf Q g).2 rfl
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨0, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, h1, h2]
      · have hb : (topoOf Q g).2 = 0 ∨ (topoOf Q g).2 = 1 ∨ (topoOf Q g).2 = 2 := by omega
        rcases hb with h0 | h1' | h2'
        · refine ⟨1, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, h1, h0]
        · refine ⟨2, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, h1, h1']
        · refine ⟨4, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, h1, h2']
      · have hab : ((topoOf Q g).1 = 0 ∧ (topoOf Q g).2 = 1) ∨
            ((topoOf Q g).1 = 0 ∧ (topoOf Q g).2 = 2) ∨
            ((topoOf Q g).1 = 1 ∧ (topoOf Q g).2 = 2) := by omega
        rcases hab with ⟨ha0, hb1⟩ | ⟨ha0, hb2⟩ | ⟨ha1, hb2⟩
        · refine ⟨3, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, ha0, hb1]
        · refine ⟨5, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, ha0, hb2]
        · refine ⟨6, by split_ifs <;> omega, ?_⟩; ext <;> simp [pairOfIdx, ha1, hb2]
    have hbound : ∀ (g : Fin 5) (lim : Nat),
        (g.val ≤ lim ∨ (g.val = 4 ∧ lim = 3)) →
        (∀ a b, topoOf Q g = (a, b) → (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b < lim) ∨ (a < b ∧ b < lim)) := by
      intro g lim hgl a b heq
      rcases hgnQ g with ⟨r, c, h1, h2⟩ | ⟨j, h1, h2, hj⟩ | ⟨i, j, h1, h2, hij, hj⟩
      · left; simp [topoOf, h1, h2, srcCode] at heq; exact ⟨heq.1.symm, heq.2.symm⟩
      · right; left
        have hj' : j < lim := by
          rcases hgl with hle | ⟨hg4, hlim3⟩
          · omega
          · have hjne : j ≠ 3 := fun he => hQ4n3.2 (by
              have : (⟨g.val, by omega⟩ : Fin 6) = ⟨4, by omega⟩ := by ext; exact hg4
              rw [← this, h2, he])
            omega
        rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [topoOf, h1, h2, srcCode] at heq <;>
          exact ⟨heq.1.symm, by rw [← heq.2]; exact hj'⟩
      · right; right
        have hj' : j < lim := by
          rcases hgl with hle | ⟨hg4, hlim3⟩
          · omega
          · have hjne : j ≠ 3 := fun he => hQ4n3.2 (by
              have : (⟨g.val, by omega⟩ : Fin 6) = ⟨4, by omega⟩ := by ext; exact hg4
              rw [← this, h2, he])
            omega
        simp [topoOf, h1, h2, srcCode] at heq
        exact ⟨by rw [← heq.1, ← heq.2]; exact hij, by rw [← heq.2]; exact hj'⟩
    have h0 : topoOf Q ⟨0, by decide⟩ = (5, 5) := by
      have hp := hbound ⟨0, by decide⟩ 0 (Or.inl (by decide)) (topoOf Q ⟨0, by decide⟩).1 (topoOf Q ⟨0, by decide⟩).2 rfl
      rcases hp with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Prod.ext h1 h2
      · omega
      · omega
    obtain ⟨i1, hi1, he1⟩ := hpair ⟨1, by decide⟩ 1 (by decide) (hbound ⟨1, by decide⟩ 1 (Or.inl (by decide)))
    obtain ⟨i2, hi2, he2⟩ := hpair ⟨2, by decide⟩ 2 (by decide) (hbound ⟨2, by decide⟩ 2 (Or.inl (by decide)))
    obtain ⟨i3, hi3, he3⟩ := hpair ⟨3, by decide⟩ 3 (by decide) (hbound ⟨3, by decide⟩ 3 (Or.inl (by decide)))
    obtain ⟨i4, hi4, he4⟩ := hpair ⟨4, by decide⟩ 3 (by decide) (hbound ⟨4, by decide⟩ 3 (Or.inr ⟨rfl, rfl⟩))
    refine ⟨⟨i1, by simpa using hi1⟩, ⟨i2, by simpa using hi2⟩,
      ⟨i3, by simpa using hi3⟩, ⟨i4, by simpa using hi4⟩, ?_⟩
    funext g
    fin_cases g
    · exact h0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  obtain ⟨g1, g2, g3, g4, hmk⟩ := htQ_mk
  have hsurv : survT5 (topoOf Q) = true := by
    unfold survT5
    have hna : noAbsorbT5 (topoOf Q) = true := by
      unfold noAbsorbT5
      rw [List.all_eq_true]
      intro i _
      dsimp only
      split_ifs with hlt
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        rcases hgnQ i with ⟨_, _, h1, h2⟩ | ⟨_, h1, _, _⟩ | ⟨a, b, h1, h2, hab, hb⟩
        · simp [topoOf, h1, srcCode] at hlt
        · rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [topoOf, h1, srcCode] at hlt
        · have ha : (topoOf Q i).1 = a := by simp [topoOf, h1, srcCode]
          have hb' : (topoOf Q i).2 = b := by simp [topoOf, h2, srcCode]
          have hidx : (⟨(topoOf Q i).2, hlt.2⟩ : Fin 5) = ⟨b, by omega⟩ := by ext; exact hb'
          constructor
          · intro heq
            rw [hidx, ha] at heq
            have hread : Q.s1 ⟨b, by omega⟩ = .prev a := by
              have hq : srcCode (Q.s1 ⟨b, by omega⟩) = a := heq
              cases hs : Q.s1 ⟨b, by omega⟩ with
              | row _ => rw [hs] at hq; simp [srcCode] at hq; omega
              | col _ => rw [hs] at hq; simp [srcCode] at hq; omega
              | prev j => rw [hs] at hq; simp [srcCode] at hq; rw [hq]
            exact minimal_no_absorb hminQ ⟨i.val, by omega⟩ a b (Or.inl ⟨h1, h2⟩) (by omega) (Or.inl hread)
          · intro heq
            rw [hidx, ha] at heq
            have hread : Q.s2 ⟨b, by omega⟩ = .prev a := by
              have hq : srcCode (Q.s2 ⟨b, by omega⟩) = a := heq
              cases hs : Q.s2 ⟨b, by omega⟩ with
              | row _ => rw [hs] at hq; simp [srcCode] at hq; omega
              | col _ => rw [hs] at hq; simp [srcCode] at hq; omega
              | prev j => rw [hs] at hq; simp [srcCode] at hq; rw [hq]
            exact minimal_no_absorb hminQ ⟨i.val, by omega⟩ a b (Or.inl ⟨h1, h2⟩) (by omega) (Or.inr hread)
      · rfl
    have hnt : noTwin34T5 (topoOf Q) = true := by
      unfold noTwin34T5
      dsimp only
      split_ifs with hlt
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro heq
        have ht3_1 : (topoOf Q ⟨3, by omega⟩).1 = srcCode (Q.s1 ⟨3, by omega⟩) := rfl
        have ht3_2 : (topoOf Q ⟨3, by omega⟩).2 = srcCode (Q.s2 ⟨3, by omega⟩) := rfl
        have ht4_1 : (topoOf Q ⟨4, by omega⟩).1 = srcCode (Q.s1 ⟨4, by omega⟩) := rfl
        have ht4_2 : (topoOf Q ⟨4, by omega⟩).2 = srcCode (Q.s2 ⟨4, by omega⟩) := rfl
        have heq1 : (topoOf Q ⟨3, by omega⟩).1 = (topoOf Q ⟨4, by omega⟩).1 := congrArg Prod.fst heq
        have heq2 : (topoOf Q ⟨3, by omega⟩).2 = (topoOf Q ⟨4, by omega⟩).2 := congrArg Prod.snd heq
        rw [ht3_1, ht4_1] at heq1
        rw [ht3_2, ht4_2] at heq2
        rcases hgnQ ⟨3, by omega⟩ with ⟨_, _, h1, _⟩ | ⟨_, h1, _, _⟩ | ⟨a, b, h31, h32, _, hb3⟩
        · have h1' : Q.s1 ⟨3, by omega⟩ = .row _ := h1
          have hlt1 := hlt.1; rw [ht3_1, h1'] at hlt1; simp [srcCode] at hlt1
        · rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · have h1' : Q.s1 ⟨3, by omega⟩ = .row _ := h1
            have hlt1 := hlt.1; rw [ht3_1, h1'] at hlt1; simp [srcCode] at hlt1
          · have h1' : Q.s1 ⟨3, by omega⟩ = .col _ := h1
            have hlt1 := hlt.1; rw [ht3_1, h1'] at hlt1; simp [srcCode] at hlt1
        · have h31' : Q.s1 ⟨3, by omega⟩ = .prev a := h31
          have h32' : Q.s2 ⟨3, by omega⟩ = .prev b := h32
          rw [h31'] at heq1; rw [h32'] at heq2
          rcases hgnQ ⟨4, by omega⟩ with ⟨_, _, h1, _⟩ | ⟨_, h1, _, _⟩ | ⟨a', b', h41, h42, _, _⟩
          · have h1' : Q.s1 ⟨4, by omega⟩ = .row _ := h1
            rw [h1'] at heq1; simp [srcCode] at heq1; omega
          · rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
            · have h1' : Q.s1 ⟨4, by omega⟩ = .row _ := h1
              rw [h1'] at heq1; simp [srcCode] at heq1; omega
            · have h1' : Q.s1 ⟨4, by omega⟩ = .col _ := h1
              rw [h1'] at heq1; simp [srcCode] at heq1; omega
          · have h41' : Q.s1 ⟨4, by omega⟩ = .prev a' := h41
            have h42' : Q.s2 ⟨4, by omega⟩ = .prev b' := h42
            rw [h41'] at heq1; rw [h42'] at heq2
            simp [srcCode] at heq1 heq2
            rw [← heq1] at h41'; rw [← heq2] at h42'
            exact minimal_no_twin34 Q hminQ hQs1 hQs2 a b h31' h32' h41' h42'
      · rfl
    have hc3' : 3 ≤ coneLenT5 (topoOf Q) 3 := by
      rw [← coneNodes_eq_coneLenT5 Q 3 (by omega), hQcone 3]; exact hc3
    have hc4' : 3 ≤ coneLenT5 (topoOf Q) 4 := by
      rw [← coneNodes_eq_coneLenT5 Q 4 (by omega), hQcone 4]; exact hc4
    have hmax' : coneLenT5 (topoOf Q) 3 = 4 ∨ coneLenT5 (topoOf Q) 4 = 4 := by
      rw [← coneNodes_eq_coneLenT5 Q 3 (by omega), ← coneNodes_eq_coneLenT5 Q 4 (by omega),
        hQcone 3, hQcone 4]; exact hmax
    simp only [hna, hnt, hc3', hc4', decide_true, Bool.and_self, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq]
    exact hmax'
  rw [hmk] at hsurv
  have hcov := canon_all_392 g1 g2 g3 g4 hsurv
  rw [← hmk] at hcov
  unfold coveredT5 at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨pi, _, hcov⟩ := hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨ti, _, hmatch⟩ := hcov
  unfold permMatches at hmatch
  obtain ⟨hvalid, hall⟩ := (Bool.and_eq_true _ _).mp hmatch
  let p : Nat → Nat := fun x => if h : x < 5 then perms12 pi ⟨x, h⟩ else x
  let inv : Nat → Nat := fun y => if h : y < 5 then invs12 pi ⟨y, h⟩ else y
  have hp6 : ∀ x, x < 6 → p x < 6 := by
    intro x hx
    by_cases h5 : x < 5
    · simp only [p, h5, dite_true]
      have := (perms12_props pi ⟨x, h5⟩).1; omega
    · simp only [p, h5, dite_false]; omega
  have hpinv6 : ∀ y, y < 6 → p (inv y) = y := by
    intro y hy
    by_cases h5 : y < 5
    · simp only [inv, h5, dite_true]
      have hi5 := (perms12_props pi ⟨y, h5⟩).2.1
      simp only [p, hi5, dite_true]
      exact (perms12_props pi ⟨y, h5⟩).2.2.1 hi5
    · simp only [inv, h5, dite_false, p]
  have hinv_lt : ∀ x (hx : x < 6), ∀ j, j < p x →
      (Q.s1 ⟨p x, hp6 x hx⟩ = .prev j ∨ Q.s2 ⟨p x, hp6 x hx⟩ = .prev j) → inv j < x := by
    intro x hx j hj hread
    by_cases h5 : x < 5
    · have hpx5 : p x < 5 := by simp only [p, h5, dite_true]; exact (perms12_props pi ⟨x, h5⟩).1
      have hj5 : j < 5 := by omega
      simp only [inv, hj5, dite_true]
      unfold permValidOn at hvalid
      rw [List.all_eq_true] at hvalid
      have hvx := hvalid ⟨x, h5⟩ (List.mem_finRange _)
      have hp_eq : perms12 pi ⟨x, h5⟩ = p x := by simp [p, h5]
      dsimp only at hvx
      simp only [hp_eq, hpx5, dite_true] at hvx
      obtain ⟨hv1, hv2⟩ := (Bool.and_eq_true _ _).mp hvx
      rcases hread with hr | hr
      · have htp1 : (topoOf Q ⟨p x, hpx5⟩).1 = j := by simp [topoOf, hr, srcCode]
        simp only [htp1, hj5, dite_true, Bool.or_eq_true, decide_eq_true_eq] at hv1
        have hj_inv5 := (perms12_props pi ⟨j, hj5⟩).2.1
        rcases hv1 with h5eq | hlt
        · omega
        · exact hlt
      · have htp2 : (topoOf Q ⟨p x, hpx5⟩).2 = j := by simp [topoOf, hr, srcCode]
        simp only [htp2, hj5, dite_true, Bool.or_eq_true, decide_eq_true_eq] at hv2
        have hj_inv5 := (perms12_props pi ⟨j, hj5⟩).2.1
        rcases hv2 with h5eq | hlt
        · omega
        · exact hlt
    · have hx5 : x = 5 := by omega
      subst hx5
      have hp5 : p 5 = 5 := by simp [p]
      rw [hp5] at hj
      have hj5 : j < 5 := hj
      simp only [inv, hj5, dite_true]
      exact (perms12_props pi ⟨j, hj5⟩).2.1
  let R0 := permProg Q p inv hp6 hinv_lt
  have hminR0 : MinimalT R0 := by
    refine ⟨by omega, fun u v => ?_, hminQ.2.2⟩
    rw [val_permProg Q p inv hp6 hpinv6 hinv_lt 5 (by omega)]
    have hp5 : p 5 = 5 := by simp [p]
    rw [hp5]; exact hminQ.2.1 u v
  let R1 := normProg6 R0
  have hminR1 : MinimalT R1 :=
    ⟨by omega, fun u v => by rw [val_normProg6 R0 5 (by omega)]; exact hminR0.2.1 u v, hminR0.2.2⟩
  have hgnR1 : GateNorm R1 := gateNorm_of_normProg6 R0 hminR0
  have hR1_last : (R1.s1 ⟨5, by omega⟩ = .prev 3 ∧ R1.s2 ⟨5, by omega⟩ = .prev 4) ∨
      (R1.s1 ⟨5, by omega⟩ = .prev 4 ∧ R1.s2 ⟨5, by omega⟩ = .prev 3) := by
    have hp5 : p 5 = 5 := by simp [p]
    have hp5_fin : (⟨p 5, hp6 5 (by omega)⟩ : Fin 6) = ⟨5, by omega⟩ := by ext; exact hp5
    have hs1r : R1.s1 ⟨5, by omega⟩ = .prev (inv 3) := by
      have h1 : R1.s1 ⟨5, by omega⟩ = permSrc inv (Q.s1 ⟨p 5, hp6 5 (by omega)⟩) := rfl
      rw [h1, hp5_fin, hQs1]; rfl
    have hs2r : R1.s2 ⟨5, by omega⟩ = .prev (inv 4) := by
      have h2 : R1.s2 ⟨5, by omega⟩ = permSrc inv (Q.s2 ⟨p 5, hp6 5 (by omega)⟩) := rfl
      rw [h2, hp5_fin, hQs2]; rfl
    have h34 := (perms12_props pi ⟨0, by omega⟩).2.2.2
    have hinv_p : ∀ (p0 : Fin 12) (c : Fin 5),
        (if h : perms12 p0 c < 5 then invs12 p0 ⟨perms12 p0 c, h⟩ else perms12 p0 c) = c.val := by
      decide
    have hinv_pc : ∀ c : Fin 5, inv (perms12 pi c) = c.val := fun c => hinv_p pi c
    have hinv34 : (inv 3 = 3 ∧ inv 4 = 4) ∨ (inv 3 = 4 ∧ inv 4 = 3) := by
      rcases h34 with ⟨hp33, hp44⟩ | ⟨hp34, hp43⟩
      · left
        have h1 := hinv_pc ⟨3, by omega⟩; rw [hp33] at h1
        have h2 := hinv_pc ⟨4, by omega⟩; rw [hp44] at h2
        exact ⟨h1, h2⟩
      · right
        have h1 := hinv_pc ⟨4, by omega⟩; rw [hp43] at h1
        have h2 := hinv_pc ⟨3, by omega⟩; rw [hp34] at h2
        exact ⟨h1, h2⟩
    rcases hinv34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [hs1r, hs2r, h1, h2]; exact ⟨rfl, rfl⟩
    · right; rw [hs1r, hs2r, h1, h2]; exact ⟨rfl, rfl⟩
  have hR1_topo : topoOf R1 = topos9 ti := by
    rw [List.all_eq_true] at hall
    funext ni
    have hni := hall ni (List.mem_finRange _)
    have hp5 := (perms12_props pi ni).1
    simp only [hp5, dite_true, decide_eq_true_eq] at hni
    rw [← hni]
    unfold topoOf
    have hni5 : ni.val < 5 := ni.isLt
    have hR1s : R1.s1 ⟨ni.val, by omega⟩ = normGateS1 (permSrc inv (Q.s1 ⟨p ni.val, hp6 ni.val (by omega)⟩))
          (permSrc inv (Q.s2 ⟨p ni.val, hp6 ni.val (by omega)⟩)) ∧
        R1.s2 ⟨ni.val, by omega⟩ = normGateS2 (permSrc inv (Q.s1 ⟨p ni.val, hp6 ni.val (by omega)⟩))
          (permSrc inv (Q.s2 ⟨p ni.val, hp6 ni.val (by omega)⟩)) := by
      simp [R1, normProg6, R0, permProg, hni5]
    rw [hR1s.1, hR1s.2]
    have hp_eq : p ni.val = perms12 pi ni := by simp [p, hni5]
    have hwfQ := Q.wf ⟨perms12 pi ni, by omega⟩
    have hsrc_code_perm : ∀ s : Src, srcLt (perms12 pi ni) s →
        srcCode (permSrc inv s) = (if hs : srcCode s < 5 then invs12 pi ⟨srcCode s, hs⟩ else 5) := by
      intro s hs
      cases s with
      | row _ => simp [permSrc, srcCode]
      | col _ => simp [permSrc, srcCode]
      | prev j =>
        have hj5 : j < 5 := Nat.lt_trans hs hp5
        simp [permSrc, srcCode, inv, hj5]
    have hperm_lt5 : ∀ s : Src, srcLt (perms12 pi ni) s → srcLt 5 (permSrc inv s) := by
      intro s hs
      cases s with
      | row _ => trivial
      | col _ => trivial
      | prev j =>
        have hj5 : j < 5 := Nat.lt_trans hs hp5
        show inv j < 5
        simp only [inv, hj5, dite_true]
        exact (perms12_props pi ⟨j, hj5⟩).2.1
    have hnorm_code : ∀ s1 s2 : Src, srcLt 5 s1 → srcLt 5 s2 →
        (srcCode (normGateS1 s1 s2), srcCode (normGateS2 s1 s2)) = normPair (srcCode s1) (srcCode s2) := by
      intro s1 s2 hs1 hs2
      cases s1 <;> cases s2 <;> simp [normGateS1, normGateS2, needSwapSrc, srcCode, normPair]
      · rename_i a b
        have ha5 : a ≠ 5 := by have : a < 5 := hs1; omega
        have hb5 : b ≠ 5 := by have : b < 5 := hs2; omega
        by_cases hba : b < a
        · have hab : ¬ (a < b) := by omega
          simp [ha5, hb5, hba, hab]
        · by_cases hab : a < b
          · simp [ha5, hb5, hba, hab]
          · have heq : a = b := by omega
            subst heq; simp [ha5]
    have hq1_eq : Q.s1 ⟨p ni.val, hp6 ni.val (by omega)⟩ = Q.s1 ⟨perms12 pi ni, by omega⟩ := by
      congr 1; ext; exact hp_eq
    have hq2_eq : Q.s2 ⟨p ni.val, hp6 ni.val (by omega)⟩ = Q.s2 ⟨perms12 pi ni, by omega⟩ := by
      congr 1; ext; exact hp_eq
    rw [hq1_eq, hq2_eq,
      hnorm_code _ _ (hperm_lt5 _ hwfQ.1) (hperm_lt5 _ hwfQ.2),
      hsrc_code_perm _ hwfQ.1, hsrc_code_perm _ hwfQ.2]
  refine ⟨ti, ?_⟩
  rcases hR1_last with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
  · exact encTopo_sat R1 hminR1 hgnR1 hl1 hl2 (topos9 ti) hR1_topo
  · let R2 := swapLast R1
    have hminR2 : MinimalT R2 :=
      ⟨by omega, fun u v => by rw [val_swapLast R1 5 (by omega)]; exact hminR1.2.1 u v, hminR1.2.2⟩
    have hgnR2 : GateNorm R2 := by
      intro g
      have hne : g.val ≠ 5 := by omega
      simpa [R2, swapLast, hne] using hgnR1 g
    have hR2_topo : topoOf R2 = topos9 ti := by
      rw [← hR1_topo]; funext g
      have hne : g.val ≠ 5 := by omega
      simp [topoOf, R2, swapLast, hne]
    have hR2_s1 : R2.s1 ⟨5, by omega⟩ = .prev 3 := by
      have : R2.s1 ⟨5, by omega⟩ = R1.s2 ⟨5, by omega⟩ := rfl
      exact this.trans hl2
    have hR2_s2 : R2.s2 ⟨5, by omega⟩ = .prev 4 := by
      have : R2.s2 ⟨5, by omega⟩ = R1.s1 ⟨5, by omega⟩ := rfl
      exact this.trans hl1
    exact encTopo_sat R2 hminR2 hgnR2 hR2_s1 hR2_s2 (topos9 ti) hR2_topo

lemma all_topos_unsat_implies_main
    (hunsat : ∀ ti : Fin 9, ¬ FormulaSat (encTopo 30905409 (topos9 ti))) :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 6 ∧
      targetSet ∈ gs.foldl stepSet baseSets) := by
  rintro ⟨gs, hlen, hmem⟩
  obtain ⟨k0, hk0, hcomp0⟩ := exists_computesT gs hlen hmem
  have hex : ∃ k, ComputesT k := ⟨k0, hcomp0⟩
  obtain ⟨k, hk_comp, hk_min, hk_le6⟩ :
      ∃ k, ComputesT k ∧ (∀ m, m < k → ¬ ComputesT m) ∧ k ≤ 6 :=
    ⟨@Nat.find ComputesT (Classical.decPred _) hex,
     @Nat.find_spec ComputesT (Classical.decPred _) hex,
     fun m hm => @Nat.find_min ComputesT (Classical.decPred _) hex m hm,
     Nat.le_trans (@Nat.find_min' ComputesT (Classical.decPred _) hex k0 hcomp0) hk0⟩
  obtain ⟨hk_pos, P, hP⟩ := hk_comp
  have hminP : MinimalT P := ⟨hk_pos, hP, hk_min⟩
  obtain ⟨hk3, Q, hminQ, hQs1, hQs2, hQn1, hQn2⟩ := minimal_normal_last P hminP
  obtain ⟨hk6, hc3, hc4, hmax⟩ := cone_forces_k6 Q hk_le6 hk3 hminQ.2.1 hQs1 hQs2 hQn1 hQn2
  subst hk6
  obtain ⟨ti, hsat⟩ := reduce_to_topos9 Q hminQ hQs1 hQs2 hQn1 hQn2 hc3 hc4 hmax
  exact hunsat ti hsat

def c0_Kw : List Nat := [
0x1000000015b000000011b41d48000000000000000000000000000000000000000000000000000000000000000000015000000000007440000000001ab000000000000000000000000000000000fb1587400000194000000024c855000000000190fd000000000000000000000000000000510000000043545000eb3e0c800000,
0x10000000000000000000000000000000007d3249500000408000000024894509c3001c42a8ab0000000000001c500000000000000051c0000000528fa0010131d43000000009157541000000000000000000000000000000000005780000000218f9001350016a000004200000000338fc000000000000000000000000000000,
0x15500000117000680003c274877300000000000000000000000000000000022000000003945e00000000dc0000036000000005918a0000000000000000000000000000000018958c0000000000004458b000005d4000000000000000000000000000000000000000000000000000065000000005d80000000518000000000000,
0x1234a50004e08c5400000001040014d000000000000000000002b55c40c00001bd001ba5395f41400000000000000000000000000000180000000014f00000000000000000000000000000000000000000015300000000006dc000000000000000000000000070000572b8001980043c001c8000000000000000000000026000,
0x1000000000000000000000015a38c0000000000711600000000000000000000000000000000000000000000000000000000000000000000000d60c9bc0000000000000004b1b800000000000000000000000000000000073060070000005000000000782e17400000000bc120000000000000000000000000000004380000000,
0x100151000000000000000000000000000000000006600000152001994ac0064400000000000000000000000003e000b209c0034c005300026400000007240000000000002f400490000005a0006c000190380a0000000000000000000000000000000000008800000000240800169001370000019c0000000000000000000000,
0x1000bc000003b8000000000192000000000000000000000000000000000cd0d01d000000c4000000017c2620c00000001d8410000000000001c800000000000000067400000000008b000d416c52000000006f0014b00000000000000000000131c0330000016c001142b00042400000000000000000000000010c0018e558d2,
0x1000000000025c000000027c60000810fc385ec00000961282d000000000000000000000000000000000000a000000002d13f000005b938000003400000000610ba0000000000000000000000000000000000055d200000000149598b900000000000000000000000000000000000000000000000000000000000000197000fe,
0x10000045489000000000000000000000000000000001590018700000000cb5951c00000000000000000174000000000000000000000000000000000000000000195000ca001775fc000000000000001180000000000000000000000000000000005503c210000006800000000ac111a80000000094240000000000001c600000,
0x10000000000240130ccda4d96d2849b42c0000000000000018547d582d8b8400005cc0000000000000000065800001122ecff64d7c3b4000000000000000040701f018150f4100d88271c0000000000002304b67020144350004006c50000000000000000000000000000000000000dc00000001843900168374000000044000,
0x4030040d0b02a00000]

noncomputable def c0_K : List Nat := unpack 10 c0_Kw

def c0_P : List Nat := [
0x12ecb008c68514243205c0ec00300df2ec05460c70654412c920007e2187d008de50c4c3e8183dc001f87d224033a0f90143b0883a1746d000b02d8b837caf3754215491014c6000b82bc220e8c608d41010a9000b62bc5d1b4f80814000c90000a62b452028f70653f00863000841f4531193e024024f48f03012002375bc61,
0x182e040482f4042432054400042a8220e8002d8af2ecb81306e1c54b0023d850151a94a0fccb0023d8d814058940949315d49000bb2e0b0010bd3fd6332931520080000002c0c3f87f3f959325273f4080000002c0c3d07e31c193f04b248032405311800218ad1f48416d4707cfb12c920009b218a2009051f057518043e400,
0x141c023340026ca214cd01bc612b0120bc0082de781048098685440088616054e32ac701b814424008f62b8c8ce4203c540008ae32051091901a1544a53c0024489218032c81e5445447ccc020000000b030ec0a1070790614890009050009b2b486288af53833410131f4007e60b800585346640c0082e0004c7d5303540800,
0x1800587e0573f87f810488280d440950200050829790477b8313d07e798173b0280340c0000702d742e23657d530b067001db770122c030858263a8131a0d1050168dc27428212980a14cd0218af28c6641ccf8c8ce00007471384f0098f49b2b601815e58ad541582f194132b8007bde7790472b45e548007bde404cae4181f,
0x10a6170c11d0f008000b90654f0500d0300002d743ace9358971815b048b07750d1f90c38c961315a2c06807cfb768220883a00c9027159380802b83e14cd02e80e401585103428c665401e5915744c5a41ccf47c334cd56834598c8ab8643d8b50b1a5551c06e1ac4b0501651c4a8ad544743c4e50a4f4328f049268702b018,
0x11f9e605cec0a07c134e02640d0300001c0b5d0845806b0dc980546a0023d8361427c670b47104cd40020176de220c345148044cd3020000000b030e02650e1995e00201788133515d130fa0815c000ad224a600c15130ba038ae0f950079440d11f0cd1316a192c60d1ac3934837260151a8b71a6152091b2054d0d63c12542,
0x109c032ca360588704c151a8eb35a15208e817084581e220dda088e0265e411e04120881c9e605cec0a2001620a035f815c90355ee0c63c12510254fe1fcf41f8080013d0c91b205420a40d0300001c0b5d07457e3709cb90650a084ea04ca60288616c531194f0513d0c8ac062041220a0351025408001420a5e411dee0c4f4,
0x11740037cd43600426cd70a1621703b000df350cf015870ec042a85d1b4220e8ae0f9440d11316a0d1646909814584b9066170c11d0f14f0500d0080002cdf026142d8eb3604c2e80e2b83e5401e5103447c3344c5a864b18346b0e4d20dc9885c304743c2e41953c14034020000b026142d8eb051612144c1cca70841b2110b,
0x12ec7c3351015c870a4d70a89c1703b0109b8dc273643642821298853550f8cccf130734186606c8400cb2288af21c133acd87904781048800582207279817268707e057240d57b8312dc69854823b0283f87f3d07e5bc124f4325ac9a4e50a5343546c81034023781a8280d2b0184403f5d0740000702ce9025662185d58c2b,
0x13e003054a70850b274d8175e411e041202a218050eca45a1ee0c4881c9e605c5d1b4b8130b71a50859cf4324ec150ba038ae0f94d03d6c365584455000d4407d1a1d40c00009598de06a0a034ac061100fd741d00001c0b3a4b423d3c2cd6e0d80c0000002c083650b2744b1a83d05109860338a9654781e4c0ff5440e58d64,
0x12145c29c217888381048800581f04d76822798177e057380993b0283f87f0356a8280d2b0184403f5d0743a4b40000702d0a368462145c1480a7888329c2180058810487e057798171f04d768223f8ca3b05438080588b5540035101f8280d2b0184403f5d0743a4b40000702d0a0356a0151c1794e064ea04c862484a5a421,
0x12d10a3680001c0b0116f32c3e44c1544a345b53a5b16d370d736c55244b9066170c0ea04c862bca31990743de411e001602b174d426de605c9a1c1f815dee0c63709cd90d8ec0a0fe1fcf41f8080016f0493d0c96b2694f0511d0f0de06a0a034ac061100fd741d10a3680001c0b0100c5b96b1a426002168d415448461480a,
0x13781a5d0740000702d712c43934800866160504e1f0ba0385721d5000cd92740c0000002d0b0142b021700151c1794e064ea04c8616c85170b8245e220c5436e00161e411c2b175f815dee0c5e605c7c135da088d9274d6370fe328f4324ec150e0200090096c365622d5584455000d4407c0c5ba0a034ac061100fd741d0e9,
0x10a94f050cb5cc0b011615c9e605c881c80001c0c565453b40537d775c40001c0b0103d1ac4b0504e85c303a813860332185b4781e2145c5440e788832ec7c790478005815c871f04d76822798177e0577b831364368dc27380993b0283f87f3d07e5bc124f4324743c03402021700a89c0116f428da3a4b42b0188280d4403f,
0x11cca23344d2140305452028a708604120ac0620a034eb0a94f051074516b2690b1800b0116f049e605c881c80001c0c3b511454295d44f50c95034020000a024de440b61bc6125c122c1dd4347e378032c88704de411c90355ee0c4f45d8c35d47c135da088275d0e00dc5c0ecaf374b117ce327947128b708d4d0d4b9040eb,
0x1049781f04d768223a424534353ac2a02c0453c148280d2b0180000703111385791188517052029e21c4a70842c19e040bce90914d0d50b1800b0116f04a0a034ac061da0887c1340001c0c444e1049785dc0426cde2d911454d52216b268d90e00b0116f0480d0080001c09565453b57d1582f195e504c131f486212011981a,
0x1511192ed180109b378b64457c3643835488305175bc125ac9a55d7b0340202c04000070240b079510811f3300d00800028092e8ec37cd33857a44834034020000a02544464345143744cd3385792bc4c2e8205401e47ccc3b5152dc23534352e41002c0453c140340200007025115f0ad79413179162185b2145c788d48007d,
0x160a05084a62144c1cc1b2100360601198a2601e605c881c80001ced7ec9b42906218e1410325fc007ee00049821901a1544a468002249b21803604054705e5382a02c04030000240b000073ac891901a1544a46802414002249b28886600560bc6504c76001e776de4380ad17916001db790131d8fd3d57e498fe5657d3b0df,
0x10000737ced0163d474a05a8884e0b9350d78c8ce0a1108a8b83311b02c044c0b7588b5030000240b000070145d8f4fe6148f4f0b35b86002c04030000240b0000742c772813860d6a4500b0100c0000902c0001d072840f46840530238509f2d86d830512b83702c04448505101f030000240b000071763d3811c2b0601bc12,
0x10bc657941304c7d218848046606873288cd1348500c151480a29c21810482b0188280d3ac8941ca142c777981722072000073b511288ab1c06e050168dc618ccb95b8384e4a0360875a888159883518733986404e27ece1268703f98521c13790e0768223811c02c0459184030000240b3ac8941ca142c77798171703b0a89c,
0x1011302dd622d532479072850b1de3c0b1420ac0c0000902d112880001ced010868d98c0151c0954e0421638cb80e814058232aa37184b708d6e0e14d03cd81751a1002a21a1427c5d4720c144ae0de202ece1088f50c5db381ef11c0b011121414407d262e9e605c054763c0b1420ac0c0000902d112880001cdf3b5e462c56,
0x103e2b3394c08e332e4b62a5392805c2196a2202b174d426cd90e16f186366308704de462c054763c0b1112880b011302dd32479420ac0c0000902ceb225072850b1dc0001cdf3b4a30151c0954e04216098b8244683445462a2a2e0cc46cff1c0296249b384d5221fa3896b2810047d382e62d42e322ac6b12c701b8140580b,
0x118636396180711e06cba0800b0115000c0c0000902ced28c0001cdf8f5200f46b12c14058008663d8d8e5138151aa17096151011d0151b03d4e0414c08cb824cb62a4242505c218573902b176180711e06cba0800b0115000c0c0000902ced28c0001cdf8f4043618e47e2d635013883d421fb384151a89a1c215100fe2e11b,
0x1470250240b859210000737c1563c2f8142104cae2980a7941314cd0218af28c6680058268707e0573f8b87b8318acd13d0bb1a426884e30504e498ba4c0b73ac8941ca142c778601c4781b3b4a38280d2b0184402c5082b030000240b8f5200000737e16484871587c0a89c000df2ecd80146221c561f02a27004638d90e16f,
0x18280d4402c8f5202e8208601c3b4a302c04448504781b54003498ba5082b030000240b3ac8942c773a5220000737cbe1c42c19c131f60120c0082ddb788e603d1a1d54c0900b0100c0000902c0001ce9488bd014622c45f3643851c8b5bc614508a8d84b838bc1a83d8601c4781b2e820540033b4a32e41002c0453c0503000,
0x15d00c37cbe2b83702c045101f8305144850030000240b00007380146642f04cae81421794132980a2185b14c462145c788e67b8313d0bb1f04d7682288598380510ed978346b88d960dd234a59583c8a569944548b311935185f158942c0bd09493015183051755d9249191879900e0b10558f2e41053c0547025859212b018,
0x137cbe768221f04d38124000072119a0e8231a0b9040b117d4f0154722d1c0951422a1609a0e2f0681646a0f4146660c144ae0dd121414407e180711e06cba0815000ced2891013c0b011740300c0000902cdf2f80001ce0490232d84c5340f2e4104684053c0585098470250d86b8584e8601c4781b2e820540033b4a24404f,
0x1054e72185d2a42b174002d8d837c042fc4c2e80e2b83e2e4192dc690282453c055340f540035101f4705e4687503000000e93ac084a45c788e62119a76822381248280d4404f37cbe3a5225d00c030000240b02c04000070042f04c7681421794132980a2185b14c463ac8942c778280d2b0184404f02c045d00c030000240b,
0x123d4d03d740315000d3c2cd1a1d40c000003a50b020e91a81405a3c125420a575068df674d90da3709cb71a6152080a27a0f6716f0493d0c94d0d51b205471291566c0d008003a50b38c09495230d86b054e78305a86033448344781e5143e5440e2bc6d2ec621703b010bf03402000098380b2d8d837d9d2f06a0f40083a19,
0x12141b2100029886224021041a5d0d637cd88548246c812dc69028245343503402000e9024eb4a01a5d0d637cd83a9263b0282dc6902824854821fc8c5343546c8138d2503402020e901c010007d3a41242d27018893a1e7158023782f19487075e50b407004001f4121f8ed3a9262fc05188de068ba038d90d8b71a40a0916f,
0x1000e942ce33ad9f0007d3a4126944100c15220062b00979c564403f3b0540bc650282421c1d7942d5340f5d00c540033ad2946875030000259e82c2f29c088140742d2701c010007d3a41267c6406855128ea008412200679c560bc6521c1d7942d3ad283b02802824534350340229c0842d2701c010007d3a4120259e1cc4d,
0x1004001f4e9225a84a0084a4003a4eb301a3000e93b1a703d4c0911a1d40b150090095000c0c688003a4ec68c2402c2853435000e93b00c688eb42807388a4810ac7709701c01000e904c61699a10007d3a486225a41901a1544a3a802680003a47d21889684eb428083888c298411f8de01c010007d3a48622402680e902525,
0x1224098580b2e0028d8d82ed2c230e32587e430b01a04c1cc220e81b6a8ae0f88f4ad440d0f33b51316a1e4aa0d164701b8690981405947129253b00d0080700400224098580b2e0028d8bb8f5ab0a543255750fc0d008000240b440ee6a4001f4e91e1a8220063b1a779c6f185a6049a501c010007d3a5a9300ea0748669007,
0x142c6002cee444092b45b21c1d3ad2d14c462142e3a47851c4a5bc120340201c010007d22409829ad12c6a0f41413a180cd1e07951038bb4b0d90da3709d0a02003240a6028ac025103b8b90640a0aa170c11d0f14f0513d0c96f0480d0080700400148890260a3ad2d2502524c5739005188de069740a5431263d6ac0d00800,
0x11e4b9066170c0d90d80a1823709d0a01e040bc133060a6b56f0493d0c94f0511d0f1471280d009e3044e91e0ea074864b807004001f489025ae12c6a0f414138008da168647931c193f04b248036b0850b8e91e007004001f4892192e1901a1544a3a8001f489218036b10319d0e001e282c13304e8008411fc8c29c0838c9e,
0x142c9d361af4403f3781a358dc2e80e2e4190282a5d00c5b0d95400353c05030004705e025ae3a81d2192e78c1114c462142e3a47801c010007d224a636c552442b17405188002e0bb35cdf361af164690981405a3c1260c169420a5120d175069450f8df188af0e8042f4231a0b1258e22307e3a0024b0ba039500791f0ce19,
0x101462000bb2e0df3607a0bc133040078a0482c420bc133060a025102d8df188042f60501cd90e0b9040b117cba37d0b1800b0a16f0494f051471280d0080700400788ec2b0096c9b1000ec3adb40a80b0a14f0500d008086c0003b0eb6c42a02c5453c05540034705e03000000ec3ac086c02f04cc1828092b40a29c0881407,
0x108e141a8b62fc141380518a17094d90e11d0156f1854e04236394b86ccde13e3c0b1110260b10a0501d0b3bcba0800b1521807174031420ad5000d1e06c0c000096c80700400788ec2b1b523d6e1813c2cc0c000000200a42cef0e16f184d81ea36394de13e3c0b1420ad740300c0000002219028bb2e1106cc940949315ce4,
0x10000b440f02341249a0501c7f2310b180eb0a8e32796f0494f051471280d0080810de601889298ec29407004001f40a30c054705e5382a3a82d790c204c8d8140742cef0300001c01001e70280810c6f184ac001e781013234560bc65001e779012309b52b45b21c1d3adb478c112142e3a47801c010007d3b0a503d1a1014c,
0x10da3709cb9066170c0b12596f0493d0c94f0511d0f1471280d008083c4ea0748616cac024e22910a01ddc25e04234601be0b1f601351e3044850b8e91e1e601889298ec295104bc0a30c07004001f4134c47a2e4193781a2e80e53c055d00c540034705e3649d030000000b42ceb020f13c00002d104bc0c030005d43f024ee,
0x10f00d0080a30cea0b5e4308f26ddec6d82e159e601889298ec294134c50a4c007004001f4096e0092b40a82c4829c088140714c462142e3a47879806224a63b0a54412f028c301c010007d429304a8701b80087a3d055321646909a0c16814059120d23c125450f9420a4af0e975068231a0df1e8ba039500791f0ce191e4d9,
0x101c010010a3b51176cea4cc670b47104c76768537942d3808078c113acf1028ef3a4e95101f0300001c011f4520000842c443c4096e10a4c0ea0b5e4308134c40a30de6018ec2948929807004001f452058154ca3c125420a575068df1e8ba039500791f0ce191e4d90da3709e1f3b4b9066170c16f0493d0c9253b14f0511d,
0x10711e06c0c002191e4070040002236858126e8054705e5382a0300002c39000083ac7b1c42c19c13235e6018890540218c52028ac0260b108850b9e3044e9300ea4cdda14ce0201103c0ec1514407d5000c0c0020501ca70210b110070047d148000200b0e4152b0090084182c2f2200604c7679ce021c1d7942d8140729c08,
0x16f0f56ec5f2b5ef2b8126e8a54d04b1901a154912c80210488018ec072191e51e06d262e93a4d40c000a70210b111e710c0b0e5e50b487074eb1ec0700400022368593844a344dc14059094da3c0b2036e5110243540a0b0bd3a4d5420ae0501cad054a54d04b1901a15402104a70210b11087074eb1ec88019e710c0b0e4ec,
0x1055be03d4c0911a1d40c0000b0e400020e91b04100c15220062b0093b02082c422ec4c78c112dc233a4245340f46840850984402c0d86b8f416540035082b8140729c0842c4479c4321c1d3ac7b2e41053c0547025859382b83702c395101f83051448500300001c01000088d8e0051bd44c3f32e344dc1538d094da202ee03,
0x121c1d3ac7b82c428140742c4478c113a46c2b83702c395101f030003845376c8e01c011f452000088d8f21c42c19c131d9e50b4eb1ede3044e91b00700400021db2384100c15220062b0093b01c4402c8643d8f46a1ac4b4781b5082b0300029c0879c4302c3921c1d3ac7b82c428140742c4478c113a46c01c01000088da14,
0x11a0591a9bf540035d00c29c0879c4321c1d3ac7b82c428140742c4478c113a46c2b83702c395101f8305144850030003845376c8e8d8f201c011f452000082d8157004f4440937c3b2b415010aa1746d008412dc23220065340f3b01c468408643d851be1ac4b0883a051bd2e41053c0547025859384781b5d00c29c0879c43,
0x1008631480a2b0094404f37dc1055c01746d4781b540035d00c29c0879c432142e82c428140742c4478c113a46c2b8375101f030003845376c8e3643802c395bc618d8f201c011f452000082d8f30ec042fc00360b6170df7044100c15220062b0093b0204404f2ec4c37cdd2e4102c45f53c0551c8b470254508a85826838bc,
0x1229197191522d4a7154617cb4710b01a02270c0570a180711e06cba0815000ced019e710c890540218c850b852028a7020ac0260b10a0501d0b111e3044e91b1100b1420ae3d27e0c14512140e114ddb23a151011b03c0c0014c08c0b0e4b63cc070047d148000205c7240553810470252e04c8584e2e8208601c3b40622415,
0x185c2583c8a474054548b538105185f2e1012c068090c815100088c62b8375101f8601c4781b2e820540033b40679c4322415008632142e1480a29c082b00982c428140742c4478c113a46c4402c5082b8f49f83051448503845376c8e8544046c0f030005302302c392d8f301c011f45200008015ca1ac377201539e1371e0f,
0x13d002020c40000d114261a0590504e85c2547405538102e07a379cb015ca171c92e8208601c3b40622415008631480a2b0094402c8f49f8544046c0f530232d8f3364385bc618d8f2830513845376c8e82c422142e78c113a46c79c4302c3929c088140742c445082b540034781b448500300001c011f452000083104e054e7,
0x10b4850b9e3044a70220501cb9040eb0a8b708ce9090b117d0b1814446407004083107d1494f3154d731473d16f3d400028a72c0131d9dd290e3279e50b4eb0a94f31407005473d000029db73412034450016f3d432034450013d4ecec034450012573c14034450014f3143c034450011d4e435034450014d7304a0344500147,
0x185c302e4192142e2b00982ce678c113a4c0020c403445028a7495cf01c015bcf54f53b768a84413a53cc547539000eb225d114c7d14807004e073800768a82640d1140a29c00381ce3c00a29c004413a0a00d1140a29c003b13c23412309e6018890540218c52028ac025102d8ec37cdf374bb130ae0dce114ddb7360b109e5,
0x137c7a2e80e5401e47c332c49686479388a4364368dc2777097428071806f8108d79806225d12e41985c303a82d79076020c403445028a751cf401c015bcf54f53b3b13c53cc547539768a8000133d932050168f049508295d41a37c7a2e80e5401e47c3387ced864793c92b364368dc27239d0428080685529815008631492d,
0x14cd104e8ec4f1da2a0eb75d0b75800760eb389d53a13d0010b758c03a13d000eb75c1101c01789d4000e84f47104cf60b1d3001e2750a401c01771d2000e275467768a804cf60002c74cb0768a804cf6001dc748261a0598305a05016448348f0495143e508292bc3a5d41a08c68]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat0 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨0, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨0, by omega⟩)) c0_K 10 c0_P (by decide +kernel)

def c1_Kw : List Nat := [
0x1001147d13f00000001c10028200000000000000000000000000000000245000000024700000000000000000213000000021400000728000000000000000000000000000000000000000200000d2469ff0000056800000001cc00558000000027d1635c0086000238ff72400000009100052000000008e0000000019ca000000,
0x13cc00000008a27470c0000000000000014728d4f000007140000000095b06ec00000001d1cb49400000002e52600000000000000039400000009ed4e001c41d4a600000000c848db7000007d5743c1eb00000001c85d4000000023c00000004cd17001bf001bc0000056000000002845a000f26e0aa00000000000000000000,
0x18d400000e000082000a2221c0001fd970bb4d0d000000001c27a800000002a40096c003886800000950cb0000001c00000001a877000fa0d16f00000000000000000000000cf41d3b00000000002d8c9000005e400000007a4005f0000000000000000004b40000000900000000000000000006000000000880000000000000,
0x10024c0009417c4400000000249c0860019c0026f00242002332680021c0000000000002bc002f400928f7000dd00000000000014000205000000000063c008bc008f0000000000178000008440000000002100022c8c4008b80000000000007ec008b40000096001022f80040c001c0003d4003d8003ec005dc007ea0492c00,
0x13164d000000000000000001762b8e8000000020f000000000000000000000016d8f8000000000000002463d000000008480000000000000020d4d40000000001dc00000001e40000000000000008056500000001dd000d136d0a9680074dd100000154463680000000194455c800000002cc1090c00000000011d8dc0000000,
0x100000001df000005a95e000000000089000001d80000046d62000b71d88b000003a5217580015c3256560000000ec31122173b800108b00000000000001c79f00000000431a70002a2280f00000000351003800000000ac0014300000001f96540000000170cc0026d1500d0000000000000002356c000001e8180005918056,
0x13ac000000000000660e40004118451000000007804417000000006f2b50100000000bf7e15d00000058ef608000a4200015b6f40000000131e80000007c79000ce078b2000000000000000000000003e9dd120000000119a04ca000000000000000980000000000000000000012e00000000000000000000000000020900000,
0x10f4190003f2a08000000000000000000000000e31ac8100000000003f60e000005b80000000001fc00000000008f57b001920013000000000000000081a3f0019397e0b0000000000769db78dde0000000000000d90000058d645add7964ab4dcbc000000f00073dd0160ec2300000000098690a000000000b4500000000000,
0x12e1280240303105460000480606c2e0c047000000004a13c7b6a8b54da615c00000132001910012f0017e0013d0020a7640087e253c400585fe000df0e87d134491884e08c530d80802dce50800954c23183703813000211782c00221000d6248d800000000001fd290000009d1f29d5f0bc6e000004180000000069f2489e2,
0x414014222645d1b49b]

noncomputable def c1_K : List Nat := unpack 10 c1_Kw

def c1_P : List Nat := [
0x1021120351e0e5302d1360bd3a45d420100c008005bd384711a37cd946dbb12c7208516000a529886009bd1d0236e8041cc002bcb6174096e400284532882a280036e00014ca1289b96dc1f55c0028453288036e116081b600cc7000ad2985200d150609f12c7200cc714d56000ad1f486210321981955402278001f48414d56,
0x1038d5078bd468870c4850c058704090a4041ccaf025120351e0e5302d000035384811c4685d36cb67155906919129c0000862249b00ca36fc2b19c052840037cd8170015641a4644a6f8026f4873a0b809054320291d8052845d024d512cb7560a20a8845585200ca7054ae0a47c224881d4cc460a0074a46f0ac040080a13d,
0x156c5c004d946d120353e2dc0c008005bd384811c4691637dcc27c4b1c81945400210861f402290ca154240ac67014e92e4e821832215582b8291f0892e8b63595a2b0100203a4480d478394e917508040000d4711a360b756dc4090a2151c3000bb2bcb8014e927c4b1c8194540328c9a32488228cd2d4bb28829018257087c,
0x10040b29916730d946cde72d3d021120340c0080077d6f4e1244811c4691d2945509023728053a4ba228894641b72402278ae0385200c7d0c8a707c8f574b9158870c4b70e8850c0ac058091dd3d021120351e0e5420100c008005bd244711a379cb7204e71c1819802290a85707c038870c4850c081718090a4db714af024b7,
0x174c4401ccb29c153a48b4291e360a6028682d95f4f4085344d03002001e35bd1b0251f1100732ca7054e922d0a478d82980a1a0b657c087454d1351a4751d1313d0200c0080078ddf5bd384912053d6511007740e9094ea73c0b738b9158870c40078d4f4714c021d132ca707c06470090a4e53a8af0250a57949734b756c5c,
0x14e4112b010508042801d4d82f030020016f5ac0902d66330eb0ec0a3acb848086754087511c4751b74d4f595215800c00800795e377d6f4e12454d671140774800794873a8cc11407590eb15cee58c0b588bd4688b58400795534814e021d411007590e9094ee58c0b588bd4688b5840947d4d135215800c0080078d6f54d1b,
0x17a5e578ddf5bd6b7916854d67495de305dd02d664e41103002001e578ddf5bd6b55809781dc01ddb3bd6a3c9da02dd93056923d5d0256854d67495d84e41103002001e9795e377d6f5ad5777d202e4eb4711d53d65485d72f5d602d6646d1f4e41103002001e377d6f5ad24548095a02a1480328c4b29c1535121360a64f408,
0x11dcac040087956b79142011360bd3d0200c00800805ed7a5e578ddf5bd8c0cc29018041a45c004d9054a600c530a8a32300605d070f0d5060008053c5a8092b4df284d3029e605c0732d070f10a5780b298d90a0a707d3d0200c008008056f5a808795e301d6b3cde2419e102d213541e28c78025e055ddf4e41103002001ed,
0x11190516137074000240b03007281701e9651a9330f4000240b030ce2e4330a406011e81700132d6d35419364263f16c418174280c00205805f75b80b37cd35a960019eb1180d0bd6929d37334000240b3488f0ecb84814f1311c46d3979cd5064ea115061e4a20a80732c5200ca70550a478d82980a7991b47cd2334a0074de,
0x11d80034cd42d00406c8e130d108122000ad224a600c7d1a4051ec5c0040037cdb33cd43606b2a9501f0ed3411f1d4000240b03007221237a85123421458002aca620802348cf16cb80ac670147b2d4472088d140a93641507c592980300cc714c2a00009374db4613c2b4cf284a2240a8158ce0a9e9000db33cd80147b0f968,
0x11682752c3539971460470180c2d12442c26088743607b168ba2b8294480d3383d4c84e002057856e0240b374db03483015ec018280cc5c2840406cb511c82348031f4a7054d81ac8848cd512ca2240a05c0ce2e4aa2acac0d0067ad3d02d39069615bd19028d223c00816017dd6e0240b37d113750f36d6a031ee5b85b2e029,
0x1374db33cb4360d41acd5064d90990605d0a03000816015b80b37cdb5a8cf0197216ca600d0b098530a8d819ca32300605c2a33d070645b2e0d406cb53b0e67b4057b0d223ca0075360bcac0414201000816017856e0240b374db5a80d20def0d54a09d1811c000240b0348339cb53b05a001e120ce67b40f01d71001e120ce6,
0x14c84e419f1351214e411030055a9f0002017dde15b80902cdf444dd8150f36df223107064a2240d41ad3d3b8d90990a16ca634c065c9193b4837bcac040aa2b0a0074ce0f4881d54201140171360bd321391e0e40c7b800816017dde15b80902cdf444dd43cdb5a9f0348031f400224ab2b482298d333c5b2e02b19c051ec00,
0x113d4b01cb93ad4f1200d2480001ca602482028ab499f307d57008a0000a2274534a4d32b0102a8ac22075508045005c478390000929882034927c8da1f90e354dc24510080de17400816017dde15b9755cd710240b6348d20cec140a92d0d407c593642600cc73980f4280c14c2a01d6b2b0102801d3383d28c4b508044d82f,
0x17d4f2090a2168ba0101b3487f2e8bb5a0465407c414584dc1d3b4d047c75284f1224d1145f41348e081742d44f52c072fcd8554f0354185ac05370d743cab5c86c504ac00007298090300a2a8a900df62945509023494053a4ba2ecae141501f144048ed3411f1d4e124d13224893447d1984d23819358203bc505cc02348b5,
0x17e13f7dca97d8027d4dc35d721b10f2ad412b0ab498a3231070f0d5060b71a0b513cd91b54b01d4d0896b0156f0080d2480001ca6804092080a818060a0330101b170013487f3782b5a0465d021414584dc1d4443450c10284a92b40307c5914ca01448d3646d5bc022d44f52c07354185ac050349200007298092080a28802,
0x17e42c2040076dde0492b355721b10f2ad412b0ab34cac4a88848c0d2480001ca60248202d7908174085110d1430400001c090300b2b12a3c451358a016018199041fc7c24d68118e01413733544048d30cd130a429018af024041a45c004de0ad74085110d143040ad00c534a49c5d500201641e9330f4cf350da4a17049d0d,
0x133c5b2e02b7f0002d0dd378048092408874168ba000b4374af0149404945141130a4000240c028e02b8823d02c204134c1f23ccf84bdda1795c4b8e01412b4b544048c74b1130a4275e0af024041a4b71a14d088cb7ed615bcd50616b0140001c090300a789e8176017e8625dc007a1f304d305dc635d8124ac0076df37797c,
0x13c8242885a2e8002f8dd2ec0581cf40b20304d307797c7c8f33e12f5712e4ad2d7685e31d2c3808209d7b2bc94168ba0120237c01176017a600229ff78cd9069fe2109e1353200c7d3646d5bc022d44f52c073a425534223bd6a54dfd3257a57d31370d743cab5c86c03492504ac2ad2602d79148030000729809208ad2260b,
0x1341e6369641e958824ec2ed330f527821501f0cf338c35fd1f2d8572a0275ecbb81c2a4cc5a2e8045f8dc35d721b10f2ad412b201818ab498d5060c95e8f7814bf360eb15cb513cd91b40b5e56f0096b0155f4c55b5f5553c14f1214b01c0d2480001ca6024823e2040ccbc002007ec1236ccf0ac6716cb8000d82d0dd0117e,
0x10a033348964145f7fcf6194f57845a3646d3541839c2c5bc025ac0552c070000702483028134400503214119691fd37334000240a031043489684c4b1c81d8480328c9384487331f0841e42f4602545e83c1236c9a838fe835624d531460cd2d4290185c004de0ad74085110d143041fa2b490831ee4d0ad82d00200f482888,
0x14f08302813012180453812d6a060a2240d406d19858ac040dc1b8da2f8d2334a0074ce0f4b53dd42011401713e2dd360bd32138000253c20c0a0100d6021500007024830281344005864943706e2d4f72b8295005c4480d032140000920c0a04c0744005854355284f460470000920c0a034b53dc215d42b50c7737c0117406,
0x1250dc1b8ae0a404600b53dd4017112034000253c20c0a034dd250dc1b8ae0a4b53dd40171120340c0894c094e836484609e21bc5200c6608cac0d20a0fd10864048613d604823e00001ca60240a04e1a85c19554022780020c532118217dff3d904258653d4d306de1168d5060e70b0b511d6b0154b01d190280d6000001c09,
0x100007298090321b0ad110d174084ad00d431dc533ecdf005042585d024b71a0d31c0ae208e1179db2042d3e9e1168d91b5070f0d5060e70b0b511d6f0096b0154d0894b01d190280d374138693d604823e00001ca60240a60d2408874168f90101b000b4350af34c70232002f0a20a832370a0161fe17c0001c1241853414fb,
0x12b0104103e22075380402b8295d013508045a02d47839510364480d0321b3488f02983208f80000729809870f5190f6001ff7801320c115a8194e04b0000902c0d28d07355852b86608e01230123ec0001d0514e0b28d06610125146044c292bc703544b288a01480300c7d2d4472b12a221234e41a4640a208f83488f02983,
0x100c53874ae1400b10009145440d9420100001ca641412034e06184d530684683a000080340a2dc970f16b04506231381e00001c088040d028a32c0115a83c4e078418fb2882a2805800007021050480d028538761c0000729809144fa0b08104c837845a39cec2d0703558541984288a08283f148037f85f00c7d7685e44020,
0x101ca62848202cfd348031f4ac0d0aa2ac88341100810e354ec2a97404d72261503780001ca62080b03587065063ed6b0445200d38078ac0d0d41c110080d229cae180b509c0a0b0e6169e03e82c205da178e06197404d680b5440d94b0d40c029182bc091440001ca64141220e210216e1b53c0a0d80045d024b725cde058ad,
0x15145044c0e38493000070200a030ae1f188058df88142084000200a030ac5d13728c882289a324022911e1f1304d47c039514d9633f112048bb288cd2d5451802587c29018af024041a45c004de0594208575081110d0ad00c530a8d90a0d5078a31e0c15a4870c4b70e8850c13d02d39069258791d1851b1480d61c0914400,
0x1034d9210a907c591448d00c621f09328cb0381860313802cfd20e21800bc0c8dc024517f85f2805800007299050498935818198503c400284821f403188d6140f106066008a41f1882bc09170013782b5d137444342b40314c2a3642828c7821c312dc3a214304f40b4e41a4746146c520245102cfd00007298a12080c4e012,
0x10387d18802628d9210b725d7404d42011120340c4e00b3f409144a0160126240001ca641482888573a8cc53c4c790bd47031178df218727685e1289f380501f00e2bc09170013782b4443f82c2319cae804b028859078a91448d064fe4480d510365d0132dc973648400007020a104c820280d0098a0216e1b53c0a0000200a,
0x13541819cae5ac11804b04e0785d01336484000070200d028130142928e2506506610a20a96b0445200d38078ac0d20a0fcd41c110080d229cae1817404d680b5440d8b509c0a0b14b0d40c028e6169182bc82889e020c12624a0161fe17c091440001ca6414e02ba012c06608ca20aa0a0fc5200d100acac058df0045d024ae,
0x11bde33646608ce9094122fd4d1351a0c08460a0a0fc5200d100acac058df0045d019da178280cce01400406caf1c0d518de1168b513cd9210e70b0d21fc0b0f97404d42011680b5440d94b0d40c029182bc09145053800001ca620d392042d3e800781db048bf0456a06138078000200d028d518c2b37c014443f1740682c23,
0x1898bf3fcd21fcd518d680b409145053800001ca60280d8a080404ad33cce7ecdb15ca804e25804b00a933288a03710000c7d2acd32208a2eca2094f2148032b01637c0117406168f90a03320d3947839590495005c5080436484354633487f414e05a02d2fcff02451000072980a0340589a24550d848a23000080280d2fcff,
0x102d390691d1851b14919029690f8a13f40d61c0a8a4834e505380091440001ca68a82b37c015d13744434174062b4320a0331f1880101b2bc703498b364283541e21c31214302d441285384f40b4e41a4746146c524640a0362802451414e020d39000072980a8a4465a47f4dcb1000084100a030a03498b5b8291d85b89c05,
0x136c007ee0b801031b1411b973244dd240a312cd41d8284e857384051ecda300d9054ac4a8a05c0ce2e40807d3d02d3906919028a61280001c0b0318f49d3f2f9711f80002c0c024da3022a000072984a0854305975174ad0c8df0047c0385d01912048280cd451800406caf1c0d22c4d90a0d5078870c4850c0b5105361193d,
0x17f85f4103e5a02d0318f0000702c138c58c5b98d790bd810997d98e7b2307886f7a130178df180951982304a2f7797c0000b5c5735d5db79def7ce0b805e1025936356f631f68b9e23d1ec8b5e88b1e440a04218308ac2c2042e404342140002d715cd7576de77be0b77e017840904a2f2fc1320c0076dff7813b2b86608c12,
0x13a48b470565344d2e0244683a150ca2d8730ac67170010147b364264285b790bd810997886f178df18095198233386a359055b1043687e3785d1f0932b0345bc084f01f2984a025935c09a5c898798da3b0aa540de7b9343d1925613c7c8f33e19157190801037e8ad400e2590498283f440205d0137813b7685e3804051036,
0x116de23d1e440a042182c2042e40434214138c56f0213c07c0964de04ee0040cac0d20a0fdfe17dfa2b5f23cdee4d1e63687c24dda17910080de174da1f8d6415040f900388ce1a8f8644f4648ec2a8e01017404d72261702696c411680b5641255c641584f150379440d80c63ca61280001c0b108cc218323ac3b214d953c4c,
0x1024041a4cf1ac5c004da4a0de0ad0d651110fe078ca0b2143521a0516d0b0b96f020d518cd9210b725d3c07ca61280b1091203564125360bd702697404c0001c127840d022330b14b0d4e6169182bc00029e10340820d95330860c8eb0ec853654f130e922d1c1594d134b80911a0e854328b61cc2b19c5c004051ecd90990a,
0x102510378c2241193b4a34f483374d41ad3d3b8d9658de1dcac040dc1b8da2f8a0074ce0f4088cd42011401713e2dd360bd321380b1080001c127840d8d4084f0155b86d2984a02c420000703409365960453812d6a060000280d024a33553d2a41f164512340318883654a32c20036ca02c5fa2b4d30cc7c0390020029018af,
0x1161fe17d330f5042587c24ccf418d30cce020829018af024041a45c004de309110fe0b2143521a0516c831687f8d90b0b8d90540807d070f0d5060b71a0e70b0e365d6f0093d02d6b0154d0894b01d473040d8d5dc8d02c205e02fca61280b1080001c1276d9849d714a13f2f8000280c0250c36a40085750ad431dc000280c,
0x13b4a34f483374d41ad3d3b8de1dcac040dc1b8da2f8a0074ce0f4d96580b10932139360bd3e2dd40171420100001c0d025070fd1030a0b214df004352185d0260516cae2090b0b8d90540807cb71a16f0093d02d4d088a61280b108e1179db6600001c12032381641e4f8a32309c5d44d8de002f1002000318832371641e8a0,
0x15a02d0250700007034de34a3a0d54a13d18104000280d020b5664c70098a14c2a2b0165080428cb002507800ae19823048c38283f4402b02c425d01300007034de208a18e4858283f0d4864402b8145b37c0142c2e174095bc08364842dc974f01f025072b8505d01351036032383845e76d982984a02c4200007048c324119,
0x12984a42c2e02c425bc0203508000073399a41829018041a45c004de8e8d3500b5664ba2ecce200ed369012b5e7255fb4fc612660516d0b0b96f020bf3fcd518cd92113c07c0941d6412550378a61280b1081230c0001c0d420f2168f9090a20101b000d42f8bb2d0d350083785957f85f20a394107f280b102c42048c34d82f,
0x1779765712e1f09318a414ad2d380828199431d2c2bc744324009e3f08ce436c7b158ce2c4e351cc1394ea525413163e56d7d364150201f2984a4f40b3399a2805820c5a39c2c52c077808325e3d3ee3c02c4257d31035087d23b190f6048c37f85f00007414059207a594804cc3d0201f4f40b404ad7ed3f18499048c38145b,
0x17f9dc209e22991143ced04e4d1f1512ed1f2d8bb500d2259059200491ced369e7254612660516d0b0b80807cd5060bf360b513d6f0093d02d6b015553c14b01c0d4201230c0b108a61280001c004e8291d857384d50600b1096b014d90540807ca61293d02c0d420ce6680001c0491e46252450764413e43206423e12f00c62,
0x13b0bb5407c47cb6438d72ed405c86c38082348965046e440c27fe4c2d44f2fcd8554f07764b38d9751cc177d1c394ea5254120cb239c2c52c0778c44214643a4255342221c543ac5753c488140c29c5342c2e5bc0201c00000de371043500a030ae0264e34cac0dc88424aa50a0b08de72560966c671bc61928659240700000,
0x12c4e353c485342251cc137c873753301c000000515c2a410d40280c93c50510123844344c0e1f4322b0e582c850d48676d2b77d1c394ea52541214643a4255342221c543ac5753c488140c42c2e5bc0201c00000de0280c2b8080499c0ad110dd744dc07000003780a03008828ac394372b43282c851f0430d48676d2b04e4d,
0x1410d4944255344d3a064468302103221ce61f00e2bc702d5992b016348b10241d508044d82f4480d0324f37c87284c401c000000515c2a410d402a5015d4f130ea1511c0c407000000280d0208739850510123844344c0e1f4322b0e576cdf82c2317cbd19c6f0499c0264e2bc7421c54794452146478c4408ce43ac573a425,
0x13a0644683001c000000a034082150a0740818d360bc0c0156a0600b948d4944a13100700000014573682a4125607809301390680d269711f800368d502e5204913039451807d0c8af1c0b5104870c4850c0d22c4ac058093011d1851b1491902936119420840d269690f975175711f80a940df21ca13100700000014573682a,
0x101c000010578084218a2298e12b50c00cac394530aa0b08ca0154671bdff20c12671e103ce70b14b01de3110e90954d088a31e5070f16b014a714d0b0b96f0080700000379050280c2b80867654518e34510b2c0e4088742b80e1f4322150a21ce62b0160255a508044e9174480d37c8735e530000515c2a0280d954255344d,
0x133cd84342319c6f0489b828372b50c38082440c20219d2bc7429c538140c28c7921c542146478c447840f08ce442c2e41c3c3ac573a42539c2c2c4e35bc025ac0553c485342252c0751cc10365537c8701c000000515c2a4140a95c850d4860020482c1226cdc0ccbc04c83001e0801ff2cc557fd3b2842a76843148031f432,
0x102c0c9742150c775d45d0000b0300937944964881d4ed9611e1f0ba678070000002c0c025505487c5453647cb60000b030092e99e049130a5451800002c0c024ae50c1244c0e514602bc7408ce41f43221c31214302c50b2b016024c04746146c52454c5508210349a5d45d5c47e02a574125637c870aca836c7b158ce00005,
0x12b50502da20216e0993c0550a14ca62488397007000003640b034b5025a067c0002c0d2d40920e5c2c8e73b007000002d40d02c0920d9f2cdfe1560105ca124107064a312cd40185c284de511e103ce709cb4250ae50cdc96c5a3e4da300d223c080a13d02d6b015390694b01d19028284182a968d84340700000014cf2b505,
0x13640a5149229c1520cdd020844f408030025b86d000d90286543087151e103ca31e485190a714ceb0ece709d07064e922d0b0994f1314b0d56b0454d1356f0211c15918105380791a0e93c0a009680b6024d40185c284b83a4b4250de174dc244ba4d8e0100ae1817404d7226150379440d80c97428418d84340700000014cf,
0x10880d0114304008984ad689046840a514d84340700000014cf9896d3f16c586607d98e4ba5f198230489b3297882837170a10997f8140c440203781630a5e42c265d013508045613c5bc080300b4f0282b5a202945411a13610d01c000000533c08984280241d4f40b4d8460342d5a43e284c40294501c00000d9411a119400,
0x17fcb38041741c3c5ac0576c9d7840f39c2c52c07794453ac5702cb953c480344e4cc3d33c9c01c00000050245d98c991813f048db00200811fb43cbd178df048bf001e0791db274a400c6200082210862847d43a620000533c9c1bde31106608c1226ce922e0a0dcb602605031100805c2850b09974084de510ae50d6f0094d,
0x1030d2281a30dcad00e0b44110308df0045d98c534a49c39dfb43ca714e05030a31e60105de311100200d91950b0b9070f0e9095641e80b2e56f0096b0154d0880d139330f4cf2700700000014091c46f198230489b001e28120b4410e280551f043410963808234c332bc090a4062dc683541820cb2214643a4255342221c54,
0x14480d032643646502471000052120a2b00a99450510123844344c0e1f50e281a334c3376c9d2bc090a406794457840f170013541e3ac5721c312dc3a39c2c20caf378e54e41a53c484746146c5252c074640a024713646501c00000052120a2b00a0326462d05155ff2cde103ce70b14b01e0105d070f16b01407000000200a,
0x12c47c03936119120496929d45180d30ccaf024290185c004d90a0d5078870c4b70e8832bcde0593d02d390691d1851b14919029420840d12575081651a80a995110dccf270091c4070000001484828ac998a32208a008a4268c92ed461f00e334b515ca82bc090a4060a887170013781621ce6354632dc97508044c0b447839,
0x199cd9194091c4a714c9c44a0503007000000150a029a52384c44c20488022785200c002989d210ad692662b40382d1014d2978c4428c783a425214304e41a5342246c520247129c53271128140c01c00000054280a0326743e0105dfa39d070f1002000b1a96b015641e80d13933444cf270091c407000000160427112438a0,
0x1244dd250ae5207d198ab3bc1951c212384c44ca714c9c44a050307f69915314b5104091c5190280d125651a8cf2700a69407000000150a00e680491303945180000200b0307c2b94828c88228022909a324bb5187c038cd2d4572a0af024290182a21c5c004de058ad6908542887398d518cb725d42011302d11e0e5120340c,
0x10506c505005cc91374942b9481f4662acef065470848e131130094929c1f28c782d4411fda6271114f40b4e41a4640a454c54c87a034495946a33c9c024710000502e6a4f81f1644d4c800274a2298025253e07c591353200e6828c784e41a034495946a029a52711229c538140c33c9c0247101c000000542a691b14140173,
0x1000082b0de9ad108140c78c44828e542c2e3a42502c5d5bc02534225d0210340450c1601c00000082b0de528a32208a008a4268c92ed461f00e334b515ca82bc090a4060a88717001378162b5a42711129c1f2150a21ce6354632dc97508044c84e4c0b4478394480d4f408030025b82e3646502e6a42a690247133c9c00005,
0x10d96b0440c06938078d469cad488ab3bca95d0070000002003081a80216e0993c0a0000200d02d0b3654c2b86608c008020b04d4b03de03d4e709c6466d4b0d41226d181060a0de08508b406e05031100810e354d229d0b0997404d72261680b56f0200c02d3c0a00a194d80045d1a4de9ac070000505000020aa2b0d469d4a,
0x1359054103e3386a380400282e5d0135c8985c09a5b1045a02d59049510365bc080300b4f01f4285301c00014140000829cc610c7d189db2fc832c9e103ce709d4b0d518104b4350d9530a01550a031ff3720426c332f01352e0a0de0105d10080dc400da571040f8ce1a8e0101070640a18d7404d401713e2dd680b56412544,
0x10d9040f9680b4d64156c410da1f970268dc2457226110080de1757404c0700005050000200b034cf7ed0b9b4431f50e76c9d2805521c54794457fcb3214643ac3b20cb27840f804173a48b53c4c39c2741c195344d4705652c355ac114683a2e024460414e01e2d873150ca2d0d43506b170010ac673654c3785d370913687e,
0x1590494c84e589a951036275131348e081a829cc601c00014140000800c0b036700456a06538078000200b03507355aa43087150ac0dc85190eb0ede103e0b40ca31e4e922d4f130e709e015c9070654d1351c1594b0d56b0451a0e8b80911810538078b61cc54328b43516f298d41ac5c0042b19cd9532049b0a7318e010144,
0x1214302dc3a2c50b4f40b4746146c52454c503670014140000800c0b9c66f0d26e82c9b8214204c832ad737f855144d628462060661f04376c9d794453ac3b20cb27840f53c4c39c274705652c352e02446041150c82d01b0a476355aa418178010f8140c42e6d7e8e7438d5348a74103e400e233911330fc380405c8985a02d,
0x1228bf3fd1e0e40c6ac57384d91940b9c8893444d238206a0a7318050500002003450c44159d281a32bca537c0134c1b154241747308d4d3541e2e4562dc3a2d4412c50b4e41a4746146c524640a454c53646501c0001414000080280c6ae710000800c0b9c8321f1482b14a2bca537c01154241747308d4d364282e45621c31,
0x110454320b406c291d8d56a9069d0d229ccc3f0e0101680b5626a5440d8034500a6b00700005050000200d9d43782d032b4037e8e714ca02754928c798041729cc600d14400e25904944020029ac5d01301c0000008035069d14a2b40337c0114c9e174692150a35463031ab3646529cc600d140141400008029ac538259ccba,
0x139c2720c472d01b0a4763488f4640a52c074746153c48331ad01c000201c014140000b03002351ae4d5633f131460080700002c0c331ad00cac69c53278ab348d5078850c0832bd390691b149190280d9d403450a7318000201c27c7c10c4b1c9db27487151e5114193f8eb0ec832c9e103d4f130e709d1c1594b0d4b809118,
0x1351ae01c000201c0000b030023655111937075690f8a131008070070000002c0c4114f0f9681190515537075ff2cca12a5e103c51234e709c8311d190294b01c1f164a312d3906a0105d070656b014d46b807000080700002c0c008b59e040510123844344c8976c9d1f49f7944512c723ac3b21ce82e024150c87840f064fe,
0x1794457fcb33ac3b804177840f2e1af41c1900a7839c2720c470914e3506b2d17e15ce14640a52c0753c485ac05338b9368c02e99e379444114f372770201c01c00014140000b030d85406c5046e5cc910201c0000b030dc9dce2404e75907a7ed0f4ce768140c2754942c2629c154f40b5bc0228c4b4e41a8041741c195ac05,
0x1510123844344c8901c000201c0000b031da1f27c08174085110dd43040ad1f488425e72560b52c61264122fdda10ce010144049132247d188a0155ff2ccec2a9505490453ca70553d02c02546050310b0996f008d85408311d19029e103ce709d4b01c07000080700002c0c2d6009e4125144044c89384431f46276c9d28055,
0x11849904a7d00204791e79fd010bd02001e479c129f5010bd027990904c83224d17f8551354728462060661f27c76c9d794453ac3b1fe7b2e0242c27a150c81593a0a4763541941817802797840f39c2720c47454c54640a52c0753c485ac05338b93b0aa54152331ad4114f009513615001c000201c014140000b030b59f840,
0x112c7200ca33488f1f0894480d220754783926a804c0b403153014140201c01c000000b21a8226c1352e0a0dd100817408543040ad1f488425e79fde5114eb0ee0105cb80910706454294d406c23494b59fa05030025450b098a7054d8540ec2a950548ae50d6f0093d02d6b0154f120d223c0700008070050500002c0c54c95,
0x137542011401713e2dd360bd32138080700b0e13da10d955000034883b808070d9550004f6841940b0e00036554680b4494d8384222945653855090256bcb9a0cba2d8ae0a51e0e5120340c54c08070050500002c381314e0ed1c3a00c54cea15086a0808070070000002cb9a0c1b2d59f3558541879208fe288590609f07a81,
0x10e14f6c8002e68a1a00b0e14d6c4002de890940b0e14d6c4003a5b40b00b0e14b6c00039e8813c0b0e14b6c0002d68d38c0b0e147a14002c6870080d220005be860140d220005adb31200d2200053db20880d22000535b101c0d2200052db03040d2200051e854f4a2240d41ad193b4de1dcac040dc1b8da2f8a0074ce0f483,
0x128e9c06c05050b5a34d5a300034e9415007000eba2c0021e9d09005050b9a2800156921cc05050b7a24001769119007000e96d0002169911007000e96d00078e8f03c07000e7a20007869b53405050b1a1c0008e930b80b0e16fa180042db50f00b0e16b6cc0041e8e0600b0e16b6cc003568c15c0b0e14f6c8003ae8b3ac0b,
0x143087a74a3a71e1a6ce0a6885a64a7a6104a5c002b69f208080700d2200b0e0afa58003829a3080b0e00d22008070dfa54004429e2580d2200b0e008070d3a5000412972940505023a4c55a48002be96004d95505da440037e9544205a41e3a3c0082ea014c070010b6d40029e98030070010b6d400816901e40700107a3800,
0x43782ea001c002b69f4429e002a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat1 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨1, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨1, by omega⟩)) c1_K 10 c1_P (by decide +kernel)

def c2_Kw : List Nat := [
0x1001aa000e9000000021e6616b0000065c000000050c00000000000000000000000023b0000000000000000023a00000658000000041000001fc401af000000000000000330000000047d730007508ca40000032400000001196c50400001b2501420000000000832131e800000000f14a5240000000485fa001050dc9d77800,
0x100000000000000051800000004891e000491682200000304000000015cd766800001b13e5a9000000000084a0d1600000000078ff67400000001b172001b70e49f00000000215799500000000000000000000000fc514770000027800000001ec3800000664fe000001d000000001cc30000000020b000000007d334ac00000,
0x10000e05079000000001b3519b000000000000000000000007652c5d0000012800000001f03a001ad5759c774002c800000002c419000000021100000001167943200000001443b4ea000000016087120000000000000000000000000000000000000000091c00000004e8000000062c000000063400000006f400000006c0c3,
0x10001a070b6000000012c5d8590000000171394d9000000000000000000b7000000000000000002468e000000008e400000004e400000000018e00000296005b80046d1c0000000000000002e400000003ecaa0002d03412000000b00000000288c225000000001705b5e000000000000004c00000001e0a11ac00000003e947,
0x1000009080000000000000000000000928004dc000024b0013500000000000000000000419ed434000005f000d0318008b8005340075000000000000029c0024c0040c00760000014f000510003309c0f00000000000000000000000a63104800000024000000002c08000c5409e1000000a00000000108200020f8280000000,
0x10000000000000007a80000000000000000060c000000055864001a10a84c000008ac0000000885f044c0000000771580000000000000002580000000824e100000000006f8d10019f1bc60000000004b001b8000000017a000c7002174280017800001b9001362080054800000000000000107001c70014e000000023200237,
0x1000002d4005923d34e1943c0000069000ae001c10bc8500000000005ec0000000001a8495510000001c000000073594001a64d1ba00000204000000073892001c90000000000001c34a8de00000001a30015000000000db624000000090c00000007c800000000000000000001c500000000003d0000000000000002443cc00,
0x100000820df2e800000006fcd20019e1b8890000000109001cb0017f0000000218001742ad6542000001320000054c0058c0000000000000008f001e9000000000000236002310000093800000000000000000000000000000000001310024d000000000000000000005880075d38000860015a1a8003bc0075400758005f800,
0x10000073c91001c80000000000001c24ac6700000001a20000000000000da620000000093c00000007cc00000000000000000001c400000000000000000000000000024c3c4000000000000000007ac000000000000000002f0000000042c8a001a00ac41000008b40000000881ef450000000076d595e400000000000015400,
0x15f000550c04fc0c05c007b8bf18c7f1f800001ca198dd32800555a400000239f48a6280000000000001c60000089c00000f27b00000000000000fe26894401381d59a2488d0c4491100177000b44a4e82a1270008821c47001c00b85000000000005f40000000001a749800000000440000000730cf001a54cc000000020000,
0x4020180500c4f2102400000]

noncomputable def c2_K : List Nat := unpack 10 c2_Kw

def c2_P : List Nat := [
0x1360d72e0046ac390a99a0141a000df3605c03c3808d99010f8000af2d85d1809d1307408198000a6224a500cfc1cc1e65c021c80026c53288b26581c6540250800244532618e0dc206500308000298ad14814504182704b11403080533dc001f4ad2188431c36065400093f0007d210533dd93024044f53e0300b002375bccd,
0x1158236a0002d8b82bc040e8bf4fda75c5a602002034010000b430612f93b6956d690080080d0040002d082b9a34cda2595a102002034010000b400af0711f6815167c080080d0040002cec0544644d9e5159d02002034010000b380306705650c220e0002c0af33c056a89c12c4506541000842187d008a266c551582b0e400,
0x13e8b9284b716cb31dcb13e4a701c8730485168812807f51800428ee3a8e8390e2385013b50d019b5514581d424164002f0bb36c056b4c0151ac09059011ab000b8360bb35d001d84f0ec210dc0327ca811cdb1d49c1605915ccf6a8220e0040e8004050d01880298b02c8b62e0af51c9d08144131a9000a6274a900c9f27855,
0x1428f23a8e401c7d224a52a4af2ecd736c046d1b114cff06549210a20007d21880238026cdb0175af2d83a08cfe304a42e42b2cc12239ae218452003b068a3128fd138761347a0843700cfc000f23a8e401c89294a92bc04299b2170590742b0e4056b4da11cba044a93ec891d04f1e44d520180d8022887c1e0af51cd9028bd,
0x1358c42e82c2b80d2a0c3291012200c1f013019b50010a3c8ee3a8e8390e238501424ed435ba1d84f0ec210dc033f081048a7020b215cd8124581d42a52856120220e0046d0003c8ea390071f489294a92bcbb428d736d4b1e44e3ec180d8026cc8f29081048c0308b20742408458170870ac571ec2b0e4b8400d9020a66c800,
0x1310ba0b0ae034a830ca4404880307c04c00390ea3c90a384ed4250d01dfc6e9086e4e017d0c540ec12d0053e356e20d53a3931a1917a2d534693146d2986b4080044d1f4cd3b4fc08428f23ba163a8e8840e4838e2055f01287153014078008da148f5146dc3f174008da3d0501e30024164546d8002bcbb2e0051314b368a5,
0x14085108d43701756fc080080d0040002d100f4a7519be451bd02404030050000a38c82044bb16489088256f0043e01b3205c03c4a410de03802288ad31c7c1e0af6ec00384ed018842188e260a62d8b8300d84451c0881b40c025085205088044ac038bb130df068040e85d180003b40623898298b62e1112bdbb52cda294d6,
0x1430613b01503401000062e8de3680307c0b73d081ed520583c002689926f2a1ca12507002689bc160f1c94ddc85a5c702002034010000b411744186d414143280086a328bcdf7183d544008ca2f050ca7152b7115d70c080080d0040002cf8884791387c06036008a2000802108627c7d760c94d5c259dc102002034010000b,
0x1030052c4f938c8229c0742c1700006200b22e0b62bc0313c0a8f636740625a9ce4e1cd02404030050000a41c244f93c7316e72c090100c014000290b05c811c04a0501e8f02e508235d42d9bca88cc809947f9a4108dc064181f42807288732989d1482008144130742b00e2a04722011020025bc0b4f4165ac7e4e47d4403d,
0x1336367426e13e3c21111038ad080531cca307d0709009011741394220d500fc0c0140b73c4e1f01e330bb130df0685d180db1d45915c220e0040e800018802c8b827cb62bc037443e5490a480633b8a986905228cb1b0c6068228e15022011435473b04b4014f8645e8b54d1ad090501e2ec4c0103a4784d4c9544f95302404,
0x127ca20088b204701281407a3c0b94208d750b66f2a269042370190a01ca6052651fe33200ac038080096f02d3d0596b1f9391f5100f40d0040a0910607ca20bc1e2ac534fc4f0ec03744df068040e85d18085168b716c00018802c8b827ce82bdd90f95242920554ee2a48a32c1a08888044ec1024b214752a8160f2693396f,
0x1030050000a8361992c14569d6109590024b930162283e5490a4815502404030050000a3bc642b441754172b2475614d42d1a55e1455a6e13e3c2114220d7413a3e2214421e0c17d12218090100c0140b0c00038110435d41e9080026f918172b0500ddd3055d20020d8f6145584a1c54c0023d85015748ab07c2f13c3b00080,
0x115c490a8d3010f81700f3780e4410d2b42014c731387c078cc0088b8305f8f88828c1f3640a024045403f4784d510874488641c2442c170300502c30384782bdd91f5d82dc5b2145a00006200862c8b827ce8784851d4d20024b90017350851d4d20588a93489904d154c3e51ca748063450d08690c839d70e0cf0d85002404,
0x12b90c184a701cd902800018802c8b802d0a1f1e23f4210dc4b774033f0002987c224a577c9e08cfe15456000b22e0af0115b278233f855770d740005130002c8b8360af2edde76d1b42c090114c7680c014003a40a0950e100ad05cd4904d151ca7450d0839021a85e0515a928408604b3b4112242206ccb22ca93bc642ec48,
0x19a4108dc06429e21f4d591d1385512020025bc0b4f4165351146d1003401028253a1e100080218b22e00627de31e44e1f0180d80243c002008627c7d3549c12c4506549000802187d0090f1d8210dc4f0ec0327c9c160cf50c571242a570d6780a577ca811cdb1d45915c220e00456c88044bb778ae1e0e00c0ec055002bd08,
0x1459e40a4b1010b0000d13505d1089d130740815d0087214814000a6288892b48c2b44143817352413454729d143420e4086a1781456a4a1021812d1e135500fe3e2214421e0c17d12218090100c0140b0c000380ec5785716115088380115b000b22e0d12bd1778c0001880218b22e09f59c3c05cac9b82d5d02350c2e8f514,
0x10190a028d81ec56086651fe33200ba044080096f02d3d0596b1f9391f4ec0540d0040a09106104d4060280c4590742535800018b22e0d1220047982115c7b094d6015162e8112248c2b00e37c0f174423b15e2f4fa3544128c1f3640a29c073bc6441c2442c174410d02c30000062e0d1381e5514241645845400344bc2ec05,
0x1174423544128c1f41cd79a4108dc064280a360490a94a36847020025bc0b4f4164403d43061034013355f02864154c03b8fa09059158482f116000062e0d100ca8014bb79c811c04a0501e8f02e508235d42d9bca89947f8cc804e47d5ac7e02002034010000b8da6841cd7204701281407a3c0b94208d750b66f2a26904237,
0x15826e13e3c21111038df03cad31c5d10a1812e4a10085168d5104d902809011741394220d500fd1e134e9095070910b05c0c0140b054ed044bb79c0479889088a93ec1b3204f1e44a410180d80243c7c1e0e0794af45c0001880218b22e0d1598aa1d0850583c0024b9be685808d4c4da58cd93fcd826cb2148202b00e37c1a,
0x18b8dd4d0dc024040300502c51001028fc16461eb559ea491e902404030050000a3cc677a04758800986640588f58476238009864c05cb7238775841622a4d225530f92018e1a4303833c1536e1812e4a1011e135500fc0901260199661940c0140b1440040a363b1f41786b424008da19054db1786b4241407a373356e33a68,
0x183cd0844e047565454a745cb3539ee518d1520de92069900d2908b41c8681d1641d88e059188305f8f88838c8242c173bc643a42544886510874784d4c9544e9ed4f953024049806659865030053cc6702c51000ea391029a4e07d4a61b1ec844e0050ca868df45cb38cc91520de4e462909635a890100ad9908f9806659865,
0x15350b8c881469571c04a851140501e9b84f8f0844451c381f53b1f48dccd5b8ce508835d04e0240429c073640a42c172145a2dc5b3a42598066598650300523d1b3051a3cc67264b63f51902c5140cb527d6734566204a021cc12cc772e4a1000ea390069a5f77cd607c92e7c4090100c01400028fd464920d850055f085def,
0x1168b716ce90948f46cc1468f319c992d8fd46400018862e00a9862f9a0e17e03e4806354889868df9308a8cc91928404e4623b51c5a8904404f9908f9bc3c5403f5d04e024040300529c073640a42c172145a2dc5b3a42523d1b3051a3cc67264b63f51900006218b802a618be68384167d88f9949005cac5ac6291d584e091,
0x12dc76238164620c17e3e220e17e2697de2e376601980901166195343714421d122180c0140b145032d4d15989f59cb9284b31dc8730481280003a8e4018524146c418008be1a054e11896a24138246642a23237e6e13e1b18d11471210f8ec101522264b2164c2dc752a8167d9500fd74138090100c014a701cd90290b05c85,
0x13cc67448864784d5d04e98066598658b8dd4d0dc024040300502c51000ea01d02869fa270197e44b114035a0002247d2187e389481307406036000891f47e00d68020a6050d81ec533dc560848524c25358b60e8051310b05ce90940001c0a2ecad1f4af2e1692483614015386113821b18d172cd210f94837952226422d24c,
0x10300502c51000ea01d020cc2206d03008ff23ca4300c20902115c6b2c46a1f8e21481429c080141a3600f174602dc93210c721c2b2e1692b80d1f0133805f834500dc92844e045cb3378322b026520de4404f908b49bd081d88e2e82c2200c1ed520588f3b04b99490864cf5ac620e50c4e091054e18c8df38c8242c173a425,
0x1008ff23ca4300c2090211481415c6b29c080141a3600f174602c46a2dc931f8e2210c721c2b2e169378322b026440848f44a1c481050ca8cc912b80d1f0134e4622e82c2200c380885a8903b0408fd189908f92c8a05cb79348954c3e48063869fa8b8dd980660240450883598654d0dc5403f510873cc673a42542c1738c82,
0x1034b3048803549e06d020cc7c04c06148003a8e4384ed218f202d6e35e69042370190a020d80e42a170da294080096f02d3d0590609d0c1840d004a21c80a19c527ecf22900001c02068a701058354c123d6c15c220e05845400344af2c80525021094c215c6b000bb2c0c0011fd3201a0884a410001f4892180338c2206d03,
0x12f11d09021301fd15c6b2e82c2987a130a306d6b00ce32200c350180a0311641d01494340192b80d2cc12200d52781b408331f01301852000ea390e13b4862c1fe2353136963364ff3909b5a81f0bca309d0735e69042370190a7f0080096f02d3d0590c185082b80d0044b1140338c88030d4060280c45907405250d0064ae,
0x14182713c3b2888b4f4165bc0b02002034012a0c3430610000727c803640b354025bd6c301ff2396d3c96e028823886a2c1fe350180a0311641d014942987a130a306d6b00ce32cc12200d51f8e22781b34019408331f0132b80d2200c01852000ea390e13b486800ab13d1e07c2f22cb828c273bc6441c2402d6e3cd6d23d6c,
0x1090e32080b804a222c03394d81ecb05c45608422278810482535855158b245c05130b90ac86800ba0b0880309e06cd0065020cc7c04cae03406148003a8e4384ed4888d4c4da58cd93fd703351f0a418020023556f034010000727c04150803640202e011e44e1f0180d80027c7d20003394d79a4108dc06428082983708076,
0x12c81d1481429c08160313600f0a4180141a1744234019408331f0132b80d42c173a42502c152b0263783201852441233b522000ea390e1008d4808db0501e8dccd5b8ce9a1609b84f8f084508835d04e928405403f8604b4784d024040300502c15000ec441235c81a28c8b2e0bc484580c4290604d480d509c7f1a8ef19107,
0x10801e3300280cac0991048d070900b054ed488ae0347c04c9e06cd0065020cc06148003a8e43860424cb6180842885c03c870acd9020b845ca6050b3048531c88022ca309cd48089e06cd0065020cc7c04cae0350b05d07090e90940b054ac098de0c8061491048ced488003a8e43840280c2b2e03a2190f2dc9320412210f7,
0x1191070910b05cec579104340b0c0e1810d00649e06d020cc06148003a8e4818b8229722f121068a3160311347a0a41829c080141a3600f17442000073450a3b8df224023520503c5d108d9020d509ca6274a21cc4c1d020574520801e3300001c9f3450a418ad37c8900ce60c4290605907405250d509cb3048a21cc8039452,
0x149c3c05cac9b82d5d02350c2e8f51491d138551246d10535118dc064f416020029a4105bc0b034010000b42ce98508d4c4da58cd902002034010000b3f896821172cc090114881c0c014003940a0a206000ea39053084571ec2547405458bd2e08a478d90204e2aca62301f0bca309cd481403398ba0b088030de0c8ac098ef,
0x11296a20a0b1f9201420a130e82981414c7207c2f51d2652d764f4165bc0b02002034012b80d380302e82c3b01527175400af358c4420ae2820941174268e43f8960282839053000ea01cad008a283d73125079a92505cd45c0bf9282a4fd245401c8e4c647c291b4a6864db844950200245ce70340102828000e58da6890015,
0x12381623e604a966325354a62f836651fe33201391f611254080091739e43151494a16b1f80d0040a0a0003950725ca61b106050ca002108ca2f8357e1e57d9b17c0583c5c97b9b82d5057a5d0238ed7950c2e0fc5d8f41e05527904b9915783886a399772c1712d20c9a4108dc060889e4280815456361000144c2e42b21845,
0x139977904b92983720a123886a080fd0609c1f8e212c4521c2b2e0562d2112c06b1511f16a10158e90a4180141a3600f174423542728a0f51d2652d764f4165bc0b020020340141c9734019408331f013380302200c3b0153392b400af378324403d34a0e41174331703f89629101420ae0282839053000ea01cad00a132d076,
0x105219098ad855100f40a0a0e414c003a8073ac932d83a0144c3a6142e42b21140428e614820218e30603600a1341c972781b34019408331f0132b80d380302200c2e82c3b015378324403d0282839053000ea01cad8557e1e57d9b17c0583c5c97b9b82d5057a5d0238ed7950c2e0fc5d8f41e055279a4108dc069157842808,
0x10884e1f00027c8922803869731250705d7f9a9255c0bf4fd248e4c6901271b4a6052199a4108dc064f4165bc0b844950200245ce70340102828000e542cea860752a8009a24105d7f85c772d26a494160f1702fe6e0b53f4917408e39859430b83f1763d07a43151494a2370193d0580800a690416f02c0d0040a0a0003950b,
0x1028283905337d80000ea0161e3201a0884a8740287088044bb1209c1609a36057124cf3b0cd86c2a34c292c4042c05c03cec055002bcfe2580a0a0d51050725c87304d9028073ad0b3a8e414c003a8df600e81347a07c2f28c1f41c9729c0701ceb42cea39053000ea27402870ab13d1e07c2f00e1a000a227c892292f32c1a,
0x102803000e03d001028030000d00220475650240453a1f030053a92c0000a00d1f154560a4180161e330d826cb2148142b00e37d8029c0742cea2e4a13544128c1f01ceb41c973f8964403d0282839053000ea4b0c01515f090592e4a12e8113b0152248c330d83f89626cb228c1f41c971481429c0742cea2b00e01ceb4403d,
0x103400001532ea24034000012160623034000014f8ae22034000011d8a511034000014d94910034000011b94d280340000149268e703400001174b52603400001474b89602803000fe6162102803000f862451028030010210c3d028030011011061028030010c260ae028030010891caf02803001001c01502803000ec26430,
0x1216612dc752aa1b60a4d2ec080240d0000a00d532e921604003be6805d848b43833e173b400052192f22c3a92c0280353e2b002490d62a3a92c0200947629002173b40203400000080240b034000016f60c16034000013d0d07e034000016b8cc7d03400001398ca28034000016192227034000012f9022603400001293be25,
0x101007288ef8bcbd8306e050bc44846860295146d4781c8fcad5442a1056392c8a0200903400028030024c9081626cc51a14e85ced0020d054bd1b2180a51e071510aa4b22817612690423701a4d2ec080240d0000a00d6f60d3d0d1532e8003bd0b8b8bc054db002368646c2f015386180a62e4a51e07134325510a9674aa4b,
0x19024b618ee10959924350001692c6f248361420c1b8153851211a2e4a5451b5343263f1a1674a8731a6612dc1626e4315211254e4048b2074581702b0e4d90210b8ba4d2ee1b608da294a6230880308022c9e06c03080ac098532c89a390080240d0000a00e490d549269174b5532e921604fe615101110210cec2650c26000,
0x13b4080240d0000a00c00990168d1869282a5401c47c298646c904b98dc063886a428082c06b36039158210a85c0951d165212f4b83be2f1f920130e807c2f00c2014cb22988c2292f2200c27175368a52b0262781b268e402803034000200951d2e4f4343f985408434404443098400703b099000bb0100728a3b1bc1735000,
0x1340192523741c710200945d2d4f4344a4ef0340002803924353e18940843440443b09900007314b305d8b5443c8d8152f62a6220c1b930235121196361d451b65d8d63f1a0731a4168d2651fe33200080240d0000a00e490d56b8cd398c80041c718c4693162a620142f130236180a56361d1e0725d8c1510a84758a4b1be17,
0x1378322a0c33392b1f013020094f434028035249a034009243541c7140843440444309840070380f4000bb010078f63a13c3b076392041200ce624e383949542c063dcf3840928d85d889360d8500f9350e934054bd8d133880f28306e4e8be498f1448465b532564f05146d99d3194d308fc681cc692200c378322b0262781b,
0x11023c4781c9089b5442a9353792c6f10cee28c1f0a41835441430984007040843020094f43451d2e028035249a034009243541c7100004018168f8370807629c0813c3b42c0600ce58d86c2041286029394544781c9089b5442a9353792c6f10cee05d8b2c81d3118a3600f16031158e9174b00a4183542728a3b340192781b,
0x11b93a2f9263c5121196d4c9593c1451b6674c6534c23f1a0731a4168f85d2c029060d5104a307c078f5071c6490d40a00c0d001293bd3d0d1174b40802510111001c10c260002ec048fc9f2a0472705836c5c0088b33ce90ac39278b515c6b3640a29c07344312c4f942c061641d38cb98d86c2cc77204a09010e8602939454,
0x1054bd8306e448465146d8fc688d1334e8be5b53299d311cc6944044924350280303400020094f4344be404a4ef000bb05c069123f000bb010f51c80327c52050a811c9c160ac038db170cf3a459074df03c2b0e457628b31dcd9028a701cc54e0e52550b018f73ce1024a36176224d8361403e4d43a4d0152f6344ce203ca0c,
0x1400703b099380f403400020094f434924355249a000bb01e4f4e4c562c26918b2250c6914d0064ae0340691056120043d4f86250210ce03d0002ec1763c1414d8e2b00e2418d37cd330d8c0ac4909d393640a29c07264b63153815848010f53d2433dcf3889363f6428a2410e934880f2498f1564f094d3042c068d85d0f935,
0x11b2180a51e071510aa4b1bc1763c561213d0d2173b5293bc080240d0000a00d6192110110002ec059416f20412350b1360492c8941701a0a95c0a0ec00ce6340192781b2b02637832358c43392b2200c2b80d15848010f5394549089b9353710cee42c068d86c860294781c5442a92c6f05d8f0280341c71408434404442247,
0x10256f60d3d0d00042d9107d071c4071540028cf6105071c407154003553c04407154ec264bb640002213b0b0ec264bb6400001c55940043d4002ed9005053638ac03890634df34cc36302b124274e4d9028a701c992d8c54e00793cfd93a5a93444930f492e523c1583c5273c8f73ce2192a22924693150b0186a178142f236,
0x13b0292c45c069474b80a00d4926807154884ecde4f4d54f1001c10210ca33d9532e8000147d950e81347a07c2f29d3a28cf60009d009920380715510110ad944003793d230884eca33d8a74e8002b651028071550b644003665601c071550b6440029d3a5fc161be4061a4a0a9500711f0a6191b269042370180a00c0d00008,
0x1088382b8781f65416075368472a49f00992934bb3b8a92292f27058278b533cec344420a4b13553c408434007028cf62213b54cba29d3a43098380f401c5546e53536525249a92435028030340002009000051765559268610753481626e412e643150e2518e42807e5a0803964d2ecee2a48a4bc9e2d4d1108026489c160cf,
0x12c0d54f0059605c95c009640f366563793d0005c95e551701a3793d00005961568306e8f02e44846508235146d5d42d8fc689bcac1cc690589b90c5491d1385512390773a05b2c8572d860]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat2 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨2, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨2, by omega⟩)) c2_K 10 c2_P (by decide +kernel)

def c3_Kw : List Nat := [
0x1001b43500000000001df5492a00000000000000034c0000000000000000000000000000000000000000000000000000000000000045c000000048538000000000000000000000000000000000a61a0e80000020000000001c9ac53c0000000290fe000000000068c00000000000055c005740000000000000008f3f0fd00000,
0x10000000000000000000000000001c60003c038580000013400000000d06a3fc00000000a84e0000000000001a800000000000015940400000006fc00000742a03500000000a537d500000000000001a20000000000001560000029c000000039c890000054ccf00000228000000054529000000000000000000005c40000000,
0x10007619875000000004c140d0000000000000000000000000000000000000f40000000178a9001264715a450002b80000000001b1000000000000000000005980000000001000000000000000e23b1b2000000000000000000000000000000000000000000000000000000000000000000019300000000001940000000324e6,
0x1000000017000000000d62bd0c00000000e30012d0000000000781e20016f000000000000000000000000000000000000000000000001940000000000480007d5f220400000000000000000000000000071c000004f0e06700000275cb2ecde1181f1b1cc254bc1584569c000000000000000000000000000000005094435400,
0x1770000000000000000000000000000000000000000196000003200030c0000000000007000000000000c07bd9b174006689e644001b5ec0000000000000000000076c004c4000009900062000480f877000000000068400000000017d445820000018400515460e83b000b11fcb800000001e6795e4424b0000000000000000,
0x100000208000000047cda000000000000000720000000000000000390944200000040000000020c5b2d800000002f4300000000000698000000000000000002d4000000000179000551906000000000846a590000000019f001c2001ca269d92580000199000c14e4002600000000000000000000000001c1001240012e000e0,
0x10000000000000002388b42011098374155e000471281c0000000000001a000000001124cc000000009c0000000124fb0007e1bc9c000002dc0000000000900000000000000000016d00000000000010e70d23000000012c3b8e4000005d00000000001780000000000000000000000000000000000000000000000000000195,
0x13107d00000000000000000167000000000042d6561d045a568001276d8bf000000000000000784ab0000000000000000000000000000000000000000000000000000000000007d000000002309400000000000000000000000000000057c2d0485358961079ce73c00110130cc00000000d8090000000000001a45600000000,
0x1000b90c8431446926c2f244d22d00000000000005b176488d72f8e13b57a40973000000000000000000000000064800248d12e80000000000007101a104070a016084150acb36940000000550005ecaa2c81417c0f4580a01454619850000000000000005f80055400605800b1d34dd8e05c195c82e1cd1e440d94a00000000,
0x4010082206c0b0019d00000]

noncomputable def c3_K : List Nat := unpack 10 c3_Kw

def c3_P : List Nat := [
0x1220112b8101f02502816525535342a53c150016e5d5710316d5454537cd9568a708cfe01029000af2d85d01ca6130a50815200089294a600c7b2241e544025400026c53288962202053c03290002b4a61481c3f4183f04b1c403290531c0001f4ad2188405cfb0654e008a30007d210531c0fa024004f43103042002375bc1f,
0x11f4022304c0900d15073010582e41d21817214322d8072b0043582d2e82c2b8101f0255342a53c15001750316d545453605d02d5b564550cc2b2a000360d72e004160a80a8cf0144b000df3605c0155808834154330144b174072cd572e41d201562187113955128ce0848800c7b2dc32210701481c29c2b2b0042a15429072,
0x1264aa21c122140802c0937d0251ca95342a53c15585015acd10016e5d5710316d5955151505400563fc2229c002c0af33c052ad5c130a5060fb0088c220522ec0d1f03609464010292bc073048b2dc3521c12214081fc8a02d5b170053655a51ca95342a53c1555cd00016e5d5710316d5454537d023f04b1c4193f40021086,
0x157c003a0ea51575540ed4195e2e84e22037018ac2b0041f025001753a0ea515503b40b57c1721c1e21444000e83a87d2b4062b01721c1e214441f07401c75000e83a8e12b4ae1647401c652bd041f55d001443840a58c341543308c4d014ab33903274d307c89008d22b8361481c1f4172b0532e4432dc352c48d29c1828c7c,
0x1428ea4196d5910159c0b5a9650a4ad170050105836439355082e4450010a3a906344d737c0642458014ab364392e4452c4d401c651f5072b8592b0043582d3396402963380544480e51562034000016e5d5710250a388e83a96d59569418ec0e11e019514140d000005b9755c4093a0ea5b56551562198070dcbb584895800b,
0x10250a3a0ea02cad37c064397007c89008d22796f1481c3450929c3a28caf2656e01d6d4096c4d16b59d6a378092b0043582d0290c4010d4c8d659569034000016e5d5710250a388e83a8fc4196d35d0a338d5270ae0290c00164404075b50b01cae33d6827567001644040a4310a338d5270ae01909378093582d3416600175,
0x12b5762dc071f8d743ca53600b5d1081f53a0b96d35d072d8fd5cceb03ce92d4e32d1392cd2f5c91d0811b2c9152c50b0980d000083e96f07c008de338a6178560f5d5714f1835c4d62c0a41f806438de024ac011081f53a0b80d000005d409428e83a96c02d74150e11d112038af01d450945c0147d2b0d90e4b71540d00000,
0x137caf224b62486706c7f220521288e2ec0d0088c094641f036010292bc0717005378532b576364163048b2e4432dc352c48d29c1828c7c264aa21c122140851013540190016e5d40d5a9605594e531460297b0d0550cc23134052acce40c9d34c1f22402348ae0d8520707d05d4404d645d4000340a21086260a2298b02d8b8,
0x10acb9074a60708605c531c0850c8b6248ba0b088044ae0407c094de024ac010d60b4a41c80a5ed475e94d0514f09d57245615e56b241145e11a0bd1c169243652e5dd3823c090016c1a1500654404c005ba338a61f85e1583d75035821c4870744a338b80cc21220540d0031ec23134a70ac0512cd80145d01c005b94e02ca5,
0x161c7601c3d37d852b58444046020015080a0342100174028da4490c4453e2e10b0997160ceb03ce92d4080053d1411d0811b2c80d6096f07c008de338a61f85e1583d756218101d1036d802a57f02d7e000093a0ea5c10a5d50d4497d3697c2a1100190e378092b00400175024e83a9704290d02d7e0f0560ec2a13c04160d9,
0x12ec0d4480e0946451410010292bc0717005378762b58736439304802dc552c4d429c3a28caf21c1e21444020010000c444e23a0ea3c9064280b019140d05544cd716023134052acce42d004353235965618ae1649d34ce01501f225120380228d45094520707d2b00800485110b7154b911400030e83a80b018a2298b0360ad,
0x13005d4f915378472b03d44046020015080a034210000b5d00731989002378ce2987e178560f76515378472b03d01914028da42c2641cb63cc813ac0f3a4b538cb444046020014f4504e4b3494b94742046cb2454b15080a034215d588002338a61f85e378560f6246706c7f220661288e3b0380088c478061f0745442c38054,
0x151436020011f417214085342a21c1253c15000ad0280c3a0ea2b98a4450d4493e2e008004005d40c3a0ea429704f0383b506478060200100175030e83a945540db2d4080051b2c800854e90306d19c1b1fc881984a238ec0e0022311e0187c1d1510b0e0150bb035120382519145040040a4af01c080040002c0c01884218b6,
0x13ad8b2e44321c122dc352140853c155342a000ad0280c0a0dd01cba000862e0eb62d001583b088a7010dc2e852540db511042b98a5d0da2c48d51ca92dc352e44353c15364162246706d1623c9355cd0008a3214085342a1481c29c185bc42000ad0280c3a0ea630341551335c5808c4d000b62e0d82bc04370544480e38459,
0x12e4451f4ac510132dc552e852540192245b214443a45629d17364165bd1803028000ad028063a98e0e50b120d86353d0c409000a745c000280d0196f460484f4314283a5b818024000000a0340629d172984c294203780228c52070002b484224a616cbb01c942dc352140853414468bc024000000a034e9158bb01c943a18c,
0x10fc002b40a858b8360bb0159637c3d25c150fa3323e150bd392411b0516a1f14c020a2258841c009000000280d1f49b8ae3d14d1920c71640008f6140543e63c3f254008f6360503009d4e0491c208862e809000000280d01ceb1a8dd2e44321c1253c27470823a98e0240003028000ad028060fc4c0900d15073010dc2b836,
0x13611a668396640085a1905022170686600085a350547865c002b40a858b8360bb66c570946915c5d015960000a858b82b4d82ed9717068654140c23707d6e060a6070534663c06e2a38e206511111cff3889a2f8f564c7c0d8df13ccd384c3648af1cc2b0f055130560ec240354404d2664530381622f542068090000c0a006,
0x11711217942068e9158eb1a852070a7180060fd0b120090013d0c40c0a16e058d8468002b40a858b80559d06d1111e3d0f8df016150bc5d01d1b050b71ad4c0208416ca7060ae1656f07ce017e362660d2606a2fc691701408a18104ed13888148bb66d121791e101500654206809000e9158eb1a80c0a0060fc002b40a858b8,
0x12a9a02907e2105b4399f4209b22037378478ed9e8d4c03b0414401b0fc95864228f4300559d29c6042c488dc1f4f4315b8163611a4485e478404e89a5019c5081a024003a4563ac6a030280183f000ad02a162e11c0d023134550cc0512cde11d1006e3d0fa150bc5d01d1b050b71ad4c020841c07c194ae164e017e0d26069,
0x106809000000280d01c86050892ecb68f1a91860c17c371b0e1196150bc7d05d1b050851ad4c0d51217809000e91580c0a0060fc002b40a218142dce43384b1c421220031ec0021889294a6304341543308da70144b2d5a61740739da52b859465a43805f529a383461209a20dc6c141a18542f0848846c1400c7b2dc6b53008,
0x13942415c57174051dcd6474a530452070d9058a70616f07e360c23c6a4b7390ba138880dcec106190891e1016c1a00900087270eb1a80c0a0060fcb8470002b40a858146a83c0a91b1583b000bb360d7014770f02a46c560ec040a45c014d91810b1213d0c56e060a6304d62c0a41f90826e35300de11c3f6a11006d3a26942,
0x1224a6008e80dcec10489306192fca71806b2650b1223707d3d0c56e058d8014de11d1006e3d0fa150bc5d01d1b050b71ad4c0208405c7c194ae164a41f8e017d0826e0d262351e069170146a887270b8471121791e1013a2694206809000e9158eb1a80c0a0060fc002b40a858844581a19c024808f47cf3479252455622cc0,
0x13b4e90be140f91b050140c14c0223c06c8405d1111c7c0d8df13caf1cc2b0f055130560ec240354404d42068b910cba13a3707cd91810b1213d0c56e060a608c870494f09d1c168090000c0a216210880dc060fc002b40a3b4056b07701058000b82ecd835cf02984c29420378023a0002b486224a608ce706dab134e600086,
0x10183f21c122e44353c274705a85884860410240047840030283b4e9000ad028d8011ae0f8140c23c06d1111cdf33e150bc5d0a51b050b71ad4c0214206809000e9158000280d01c040aa36215ad15c251a457174056b0d91810b1213d0c56e060a608cba138880dc060fc87048b910d4f09d1c168090000c0a216210002b40a,
0x11854c0220c17c8405ce11647c0d8af01c5c014de11d1006e3d0c0b739015145121794404d42068e9158eb1a8060fc870494f09d1c16a1621218104090011e1000c0a0ed3a4002b40a362366bcbf1ac99002198d815144bf1ac99050e42d8dc2b8361f417215ad8dc1f5b81829823220522ec570946915c5d0aca85101354019,
0x1485622f5500651e1000c0a0002b40a6d1b10a5b015433000b8350cd011244663c06e2a38d1111cff3889a2f87c0d8df13ccd384af1cc2b0f055130560ec24034ba1488908c52070a70616f07e366bc046b94404d5006530381622f542068060fc87048b910d4f09d1c168090000c0a216210002b40a361b20be141b11b05036,
0x18f636311b4000ad02803130544942403404490cc2f89b258d530ca31f16b2413823e3225c3c48e2c489012b89d6cc4d29820378024808f24cd62c1572450826d24364ba14a353021e3088908c520703f25438274a7180151450b1223707d3d0c56e058d86ca18104ed3a4b910c870494f09d1c16a16210060fc090013a26932,
0x1258a349cd42b4283accc4989a6d51d0816b3453d1421809007138ec0e11e0185c12cde0257402943124080040d065510b00a00e3d3a8002b4052e9634a83e050228546d85c0f3a0443a81e2105b2182329c3a42c268d8c4474204f450860242206601c4e3b0380200147806034195442c02803000ad2ea3d3a8300545100219,
0x1000ad014ba1e52912c7107d2800ca414c962692c334eb0a4ad3550828caf41cb621c1e8c8973ac0f0f0df85822474204e4b38602401c4e3b038478061704b378095d00a50c498f4ea8a8ed3f92b020014c0ec034195442c0280358d2a000ad014ba051b603e16088ea07815144861c6370984a4a50a0e81f4a0a60700329053,
0x12bcdf13c841c0a22582b0f052070d90e4a70e8560ecba1e5392ce2a3b49a4b0fe4ad303b163498cd3847c1d0071d4e015008005120380d04d450400a00caf1cc002b4051510a6dc2321c1e29c3a3ac0f42c268585c8d8511a12d051b68a8ed4c0ec58d2a2206601c4e3b03886024020014f4504742047806034195442c02803,
0x113d740282b0f143124d90ae3d0f8a608e151b488044e81648707950018eb03d1f092161e21914414316370990a6dc071d6341b8e0150080056f1093d1411d0813a0b9120380d04d6d0b545040d7494af1cc0a00c560ecba1e4002b4051509e3003f254008d636050c525c3c37c150fa3c1254202a151b6332d975024e811106,
0x1360773582d5b02e4ec6e8d4c5055b821c1d5bc4253c154742003400028032e04c0900d2e8791509e000ad01636025b903cea116161e00731a341b9750253a0b8df13d6d0b42b0f0d71dcd90aca608c88045500191f09219144560ed1d0816f10887074b813024034ba1e4542780a00d4f0540d000002b4058d809055b8024df,
0x1088a7378093582d220112b8105d0215b068540195101303001028032e04c0900d2e8791509e000ad014084bcbc46c143a06b53032030010000b020b701c853b8172143221c1d5341453c27468bc470823a0553a8451f025028035101303001000ad2e4082dc064b8453ac0f01c37858223b0388602447806544112242329c2b,
0x10e8d90e4ea114076e8870750b0993d1414f0551d082366e40d000084bcb81305427824034ba1e40a00c002b40518838478063b437544112242329c2b3603c0a84f378095d0c61583b5bc4221c1d2e04c0900d2e8791509e0280353c15034000212f000ad014076e8484f431428605b82b2985b214ee0192e2d8fe1704b36077,
0x10c8b601c8405c5c014ae0407c094de02544039740291318d431260d2623d20c691707131c1408a1f2061703cf2200ea11487074c0394b81a42415cba198ec0e2180911e019510440a00d4d0a91d0814f055252e40d0005717405188002b409018d8221bb088151e218092341b91e0193a0b9510456d0b48908cd71de1703ca7,
0x10d2151b4231361703c550cce8110b70c8ea078b90748416c8608c0a00c051894d0a91d0814f0540d000002b409018a6225bd260691700085a0d0549f14414088008da16864ef02943125750263d3a8df33cbb15c5d0a4251a4b70c8b90748416c8608c886ec571742b2a00a00c051894d0a94f0540d000002b409018a6361bc,
0x10010a0e8a64c4002b409018b87104d2dc3208834210172b8101f0255100e44c63834610dd3083cb4388d42c1be1585709469154332e44521c1e3ac0f2e866858ef054513b038860244780654411225bd8dc2642839361bc0280301462454b15342a474204f45003400000ad0240629931184371b01527e0c18d1203945040af,
0x14f4505bc4203400000ad024064cd055c0b85d00a590d65100e4fd3250c495b02e4cdc244c638e5c18f4834ec6e8b5c08349f1b5bf1c4c78d4781ac995bc42540060340047c24864ef000098da1686a1e055c81441431618092341b91e0193a0b9510b16d0b4bb15cd7160251a45717405188d90ad6f1080a00e370993d1400d,
0x151134074b8728862e80002d4e01ceb4d46c0d8618546d830633a0554480e2d82951502170055c0b8378095b02e4fd325d00a4ec6e8e5c950c498d4c50fc958f430055c887c8186dc73c8803b9c6300e52f1c5090572e82c5400647c24864ef85c0f3a8452e1c48dc2615c5d4283a3642b29931028030146247420485c3494b9,
0x10c8b6134220d0251a4550ccb907486730ae0407c095444d0eb4d574318064cd6f1094f0554d0a80d0000a00c05188002b4091e82329c2b2201136005540db174293a5cb2dc3221017014625342a5bc42378095d0c63ad3553c15034001f025511340280301933000ad02486731071f0652b875380544480e034000000b02407,
0x11e8002b4075b9d13b8b62488405d4f7387c094ae0414404c8804550064a41c96c1a0de0240a00d740840c004091e8002b4075b8867405b214ee29c2b2d892360f053dcd2b81051013220112e82c54019290723582d5b06837809028035d021030010247a000ad01d6e2e1cf1745615cd90acba0b0a60715036c531c0e925085,
0x15d0215b0685401951013030010247a02803000ad0312e2d8292e05817005014623582d5b06837809028035d021030010247a01cf1000ad361d40e90b120a64d93d0c40a00c0c004091e8073c4002b56f74c6042c48361d2299364f4315b9d102803030010247a000ad01cf12091d09cea2714e07486740b873c0a00c0c00409,
0x13c882474273a81e5381221885220522ec3b15c3c1f0360a84f2bc070102917005364162dc55214445bd185101354019378533a45602c045d021030012b40c000080186f1fc4a2381a19c02230002107d22486214322d8925341453c27468bc470823a0443a81e2105b2182329c2b361d45bdd301cf13780929072220112b810,
0x13b04186422054788d09b424b02911d35cf0170053641629c18478404e89a5b0683785302c045d021030010186f2b40c00008858b82ed6e7583c1583b0a84f010292dc3517005534142e84e364164682f3b0415bc1f8506c864228d8300d8610549f478403785302c045d0218f01b5081a030014443d0186f2b40c0000885a0d,
0x10680c005110f4061bcad03000022162e1394900512cd530c5d01d6b240b70d4cc3893823d4d050fe38e324e11a0be2b4b47020e140f86917130380de14c0b011740863c06d42069110f4ae1d4061bce017d121780c0060d3c8ad03000022162e015754640900d010c83051f3cd1e494915589323937068e7134e600c7b22037,
0x13ac6a02c045d0218f01b5081a030014443d0186f2b40c000088593a1acb601c842145c014880dcd9058ec1056f07e1908a360c11e100de14ce915a3c06d42069110f4ae1d47c194e017d1217a0d3c887270eb1a80b011740840c004061bcb84e4ad0300002216051d7138bb758ec1056f07e1908a360c0157551e1023c06d42,
0x131d1a0bc7020e140f94404d1e100de14e3c06d42069110f4061bc87048b910c0b011740854f09c0c0051c16a164e8ad0300002015775da83dd91a9d8002170561587e298ce377701f8d8515b81686041360053b43717407224852dc3521408534144682f8503e051d721c9c2e1391f0652b8753805f834f24485e4784037853,
0x1148cf3fcbb034570f0251902a13c04320c122d572445c01524364d9058a70621e3096f07c38276360c015774870494f09d1c16a164ea3c06d110f4061bcde14c0b011740854206932485622f5500640c004ad030000200b0d0550cc231340512c5d01cae0d87d214880dcec1061931237770b70d4850214d052324e22876e1e,
0x101d3d1080d008005bc861400d008004f4cb3440d008005ad3f4040d008005853b3400d0080055cf42e40d00800494f30540d0080053ccc0800d00800474c90a80d00800534a12a40d0080051cca2c40d00800455ea0000802c00034022b4d530c283ad6b240cc2f93823c9b77a3225c4b1fc3c48c1a19e2c488023a10135488,
0x15080a445145d404029e201d3d0200b034022b40c000ea3c90a3a0e2419e82dd081f4d743ca53613a0b96d35cfd785704f0cb780992a974368074f40802c0d0096f219614ec003a90a3a0e24180a7887e4207d294d84e82e5b4d73f5df264aa5c13c02c045d00a50c464443d0200b034025bc865853b2b40c000ea428e838906,
0x102d157a80d009253cd1d324000521742a157b1e9419e8000f2428ea3a0e2281e7019e6000f2428ea3a1077a5270287c351e5289e45ad3f0010701de778cd530ca31f00b500d90e4c120087078b7154851116b4fc003a8f2428e841c06798764404637c055080a1753e5d4042b40c0200b0340200006210b6218c03600b50046,
0x17b0eb03cf32061e308382740802c0d0094d284ad031253cd1d3240005217429ef280e92ece350cb70d485020b12347f228075094d28547328003a8f24280a7b4a03a49438d41214081fc8a02c045d00a50c464443d534a151cca2b40c034020200b000ea3c90a01d42280e32d20e4c0367ace91b4eb03cf32061e3083827408,
0x1534a151cca00006028f57c000052175194501d443641629c1802c045d00a50c498f4c48dc26429ef861ee0e09d4f4cb0200b034022b40c5bc860001485df00e11e018ed19951044bb0348921425190850c804320b601c5c014de1d91011942028ae0407c095750100a7b4d90e4c12008707807509440391318e0d184371b215,
0x1514254207d1f48e4e82e12c7f5b47206867294c1008e8220112e82c5400647c248642285d4629c3a1700537876440463643942c268d8308f0495080a5d404028f5034020200b2b40c4f4cb00014018867c8a042d453cdf13acdd3a4bb38d433641629c183048b23c932e44321c122dc35214082c48d1fc8a5bc8655cf453ccc,
0x10080802c0001c4a0342519004320c17cc8e4dc1a39c4d398031eca42dd081f53a0b96d0b4d73c0b9074867c85c014a70e8d90e50b098de1da360c11011a3c12542028ba0b088045750100a3d5500191f0921908a17519573d00802c0d0094f3313d32cad03000050067d46d8506c3a0550d8612d82983063014774480e358b7,
0x120c1428a3c3d8001c1f90f81428a3c3d800851f81180802d4251c00441f71240802d4251c008f0f60280d009757d80050947010ad0300a21c005d5f67d40712800050a23d40712800028872810b510f37d0eb2e8e9250e3504a70608f24c87048850207f2280b0117402943119110f56f219573d14f3314d28547328ad0300d,
0x1429fd18e0d27d1203a1703d45040ea078af01c865005c0140802c142880d0091d3240a21c07128b7334853e0c1524de3dc00361fc20007128f37ec0030549205253cc0802e1e7e8003cdfb15407128e9520002dccd11007128e952000214f831c14288707e400879fa1b40d00a147e0003a5481d8ad03007129107dc00378f7,
0x1128eb52c0021d4c03c0802d1d32616808003ad4b248ae040a41c9440396c0b91318d3b1ba0d27e351e0de3dd4f330885280a21cb73356f2180d0080802c142880085a020440a21d50804002214a0180d0091f80000542010900802e197fc0047e003123c3da377f800865ff0980802d3d32d0a7f4008ddfe0e407128d87f000,
0x12be0a382090020b1500802d1282000382090d0053e45581c23818002be0a0380d009458140044a08134b7334053e40008e060ccb9810053e400156070940a21c7d534005160512cde3dc5d80c00014f921488528853e087530001f54d4f8b73340d0080a21cc152407128853e087530001760311407128eb52c002e60407807,
0x47401c4a1f54d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat3 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨3, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨3, by omega⟩)) c3_K 10 c3_P (by decide +kernel)

def c4_Kw : List Nat := [
0x1b392b50e4500000001908daa500000000000000000000738000000025c000000000000000000000000000000000000073c00000008c000000005980047c000000061a6b000000000000000000851857a0000039000000003f1f18a000000006ce2dacc0000000706c9000000000000000a6c0000000aa656001675896400000,
0x163000000000000000000000000028d0018d8e4005e4003c000785af0000000000001bdbb89b204002bc004f6e551c0092c0000000000000000000298cb400001360010f000c11f6330000000000910aa0000000000000000000018c00000005ac7c0000096637000001c000b3400188ab000b03d4ec00000000000000000000,
0x1ae9bc61c00001ae691210000000000000000006b0dc480000029c00000001d83c8ac00000004b8e2930000000081c000000000000000000000000246a6b29000e14dd4800000000920023a001030017c00000000003fae94b000002db0000040800394007547eaba380000000000b9d69000ff0013c7e578000000000039c00,
0x199c0000000002960029d0003a0281c6dc00001334296a002ea00000000000000004c6f002eb0a006002cab680000000098c693c00058050013f19469000000000000000000000002b0d87131c00a98d52793b000000000000000000003b400000004c4c40000000000000000000000000000000000062e8e000007480000000,
0x1000006fa29000fb669f400000001320024e00271001d6000000000070c004d40000258002cc921465b000001099bdbf0000000000515c49b1c595cae0029e7a4000000050800730000000000000000000000000000001cda44000000074c0055c0000000000000010c000742680033c0041800a700000000000000000000000,
0x127ccd000000000000000000007643e03429000000011726473000000000000000001ea42e83000009825f00000000000000000000000000000000000b526100000000000000065a929a8000000056cbb000000000000000000b216c67bc00030800000003d04c8a8000000041d2700000000008240000000000000000095400,
0x10008c000d4000007b800624007900000000000000000000000000000014d4700064c00474006ac0000000000000008e0008a2340046400368007cc008140000000000000000000000c900000301001970009403c56000000016f5000000000000000000000000149a10000011c2a0021f001ca000000e288001df13c209b9d4,
0x1000000014c000006ec0000000001948c800000007891e000000000000000001b51b9920000036000000005d8db454000000072e2eadc0000000002c6000000000000000c9c0000000000000012953c000000000079566a4000f7001aa00000000000f400a8c000030200213a1c000cc00000f1001e600000000000007a0005e,
0x100000000000000091c000000058c00000f36d126000000023b2f04a00000001c2698fa0000000000000000000040400000003662700000876d9000009000000000221b90016d6a47800000000000000000000001b81b04400000001c91b512000000000000000001ed8d40000000614cc000000000000000000000000000000,
0x1044007c1e501c15000cbad09800249000000000000000000178f63c0000000031270ca0000000000000007ac00978009fc003bd0d00000000000000000000000000000000174002d300000bc40000000539fc3e00000000489880000000000000000001f6da50000001140098800201713a800974004b568ae40000000b224a,
0x1164f9410000000029810401e0b621e1901e8fc301dce9000000004610c4e1691115dec0000020e108d00000000000000013952c00655fa6e8d337a3100000000546444d2103b4616538d14b1d6ead8000000000128bd92f000a8000198f8fd00000001a74e9340000000000000000000009400805a002c1b00183002cb00000,
0x4010082712493]

noncomputable def c4_K : List Nat := unpack 10 c4_Kw

def c4_P : List Nat := [
0x1001dd030051f2678b4090011b5900c388008554d670c10184b3ac442e0a6001e56cc0b0154e21d9b3ec4a58c198b003300538ac002b4842187d410e10162a001b1214b64f52601e29001e3214e875cfa01a283812538d6202db32bce0001dd518055147c8b96106627009b2000841f4538ae26024004f4a50300f002375bc0b,
0x14a4370181f41c10350250020173c055a80b28d6f8d41f1bc021840026c53288cd8d0080052d8cc0089cc9032051ec208c803300002b4a6148191450b090a61b8005ba050140b01cd92d2310200148e300021d2fc0c47c6006e2f009650008e224535444c545b547db4020010000c02cba93128448a72bce05162e51d2702001,
0x10100a01dc8270946dc08005321340d115658ec00028ce4001124d103f0ad6d8000100a01d75378c28e808005422480d09800379742a2390ad2b001d9748100723817091001d96e811906370a4e4001ce7341041c621312a0807c000ad274a600c3438c1a1804a598024a4001f4a5224a621b028d84b3ec211ec00294a621802,
0x1378c2024005d02600233760040400a210a601c0d9023f020014e63e002333540c0e23d5d0a80000b378026dc08005321340d115658f00002cce034fc5d0a837c1b444932b4e5270947256815cfd0192629c2774c052152d3a52c3641a2dd670016e531e3760040440a965b200c3414819000842989d2b4e5044cf1c1010f400,
0x1749b5044ab3f1742a11124cdf0e4000140a01cac0812802001448a70352e515b30000b2b88690410071bb6edd3014c16e8d9400080053d3fd256e4008de1f76404032423f1742a0df06d1124cad3949c251c93f829391cf010d50e00d90000760040400a2123329807968e40a0fe73c047209435414274e55ac632b01b4e1b8,
0x1001ce749c9148510182942c24360270016e8140b010a727d011709104095001c9765ce310e40a0fe001c973810254611481900c340009d2b4a229808045010f4cf0a89d0d002184a30dd0701852064ac080a7144060a50b028005b96a816010140a759b8024004e4630301d002335ac072a1753f000028de4402b6f0573f400,
0x175d0216ce625d3070cc300004274a637411321371884c4a82090c00274a62ac0339cc25d0a837d2f28c1573c040182929c2774c053541442c0a3641a0016e5aa05010cf02a7a099750600c9091124dd806cde008008de1f02c0401caca7d01170910401c7601b2b4082707072452000cf37c04738a2299d24bcfd1596804095,
0x140d734cd417050f5b8dd4c8ab2a4517008392dae9285a1f5cc190d225d686fcb5924080054b5b40001d040140a008200440c9b16c34e484d8e8020010000a031686fe47199310020b8001304dbe0cd6b002007fc12215bd38e461fa450000402c06519aa2c6989101f2a84d5a800274a62880215ca9144960847b00ce72a969,
0x12e8b05a0573f400725d20447e400080053d3fc0d1156505901030061190b090a61b8d82b0ba084de0096f02c008ddfa014d433c0b7156f02814288c573a4e0016a804053558d934354d00082e040483e14d516d40c9300002cba084ab0401c74c122980828c25738c46d0362b039760092702a72035000d833cdf350bb014ac,
0x129c4601c0c44018400165d02659045030010245442c2436071378023380d5bc0b73c0428c150023782804351fa02e503fd3c4000d000008dcd9024544bca709dd30140033c04738a237cd81c4a744d2851525384fa2bce01f50421ca62e5700200153c3a2b0200000502807211b3031c76d0080051e1300d14d5193c00028ec,
0x1318de0ac9c25111038a3055c9149cf011d301400828043500a360079e071338113782b4040c4440e01a513641a02e505bc0b73c0428c150023782804351fa7401133c7040428275717245273c0474c050020a010d47e80a360069442b4445537c712b408338c673c0428c1529c270020a010d4028d80189d5c408270282b055,
0x15b805018d402d72714ce034d50400a01906138a2948008dd6a82805019fa94c114042833c2a274082b0c729c4642c0a02dc6354c55bc0b0023782805019fa28a520ad11154df0e400828050180a2b0c7714ce034008dc057e8d402dc65ac3271000801fb0482270c61708007ee0404c654045c2441007000739d2764811c4ce,
0x1738c42702a7203500005350d82b5d933c3f004091500d098d82b175060ba084de008ce034008dc05440d402e75099750600c0e00a0516b01c008cd10355db13907040a2314d45c80a321fa94d6f02c008dd6a828050197e088131960107e050a5070190b028005b96a019fb028c81190b090a61b8d82b0ba084de008ce03400,
0x182ca2428ff405097e27b265e53045e2b4863edf82604a58cfe32419955621587f95131720eb1fce3588080054f0e94749c0001c0a00813774cc1f40c9a10117091001d973811270a75152544d28384fa2bd361f5046a53521cc1154803ac7f6cdc70200153c3a2b0200000501c0a044847940c9901c0447e74c122980828c25,
0x111024268111f8ea12dd3015e4264d90905e2b50a0a604194005b80402c06539fb725f96d41398c2442846360270016e0100b018a70b25a046590181f78905800131993141c065ac072152d2dd6729c273641a0016e8cd4c0120b029d804e5b188209604c4a8a47240215e0395c9c0a05f959fb194120f8a711a050a40726000,
0x1075cd7bdcc140af0c5cb0085725e5f7d65e28c4e3ee5d41c1032137350040401c738810016a0100b048a60189d748f5374a1579d95d1ca2da5c46d64024000000b0354d73c71378c2338c65d02627094030e20181f5325b8001341c0628c15724527648174c053641a73c04354145ac070016e8cc0482c0a04e790edb22b8b9,
0x10000b0354f3a8104184e350150016a0100b018a30c44e2880841c1027028351d040016590452b05529c2c5bc0b01c0e440185d026002375a8048280b035fa988e93a1062d92d210e52b01b76574535cf57c82280cc4b0cb37139410ca3d173024005c8585a02f56138378020016a89c0402c12299fe0189d7480d9f5ce24260,
0x18de330120a02d804ec5520010255b30edcf010b9110d5040ea12d0607de433a000882e1cc1398de61994f3a9b411c892104d189f81c9c64e8201f1c81c09b334021849d020a30c5fa98852064a70b0ac1540703910060fe0c0cc26cec07974099621655014d6f02cce034ba084008dd6a0120a02c0d5d975474832e26102400,
0x13906070c1127012089cf096010dc030d0a2020a7995fa0309c0f500044cf0fcac080000140a3610a418d401dd9030cf1cc2f339e6169e5990ec2c0854f4bb0d9b04f1b52ac5c244131941007205145d3048b759d4d388000140a3610a01dd97ec0c29e651c4a3055cf010d9400d50e0080053d3fc0d5d8de008ce0356b01c00,
0x10e0d47196b01c008de330140b7e9dc194120f80082dfb8105b5e4882c41b9a8ec2c08d9a4bb0d9ea749b526864420255e1fe279bb7450425c8e5944d5a8d3190030d052065cd41ca704811271d220412089cf096010ddfa0309c0f500044cf0fcac080000140a361063500776569300f028ebd9a0cd2747c99dc75dddc99829,
0x1080a01d0000140a428d401dd95a5fb275045e9070449c001d9735ce2c897415d334d3e00005028075a4a01d0130483e8041f814290010a41a0b018409b010254211edcf09505278030d0a2021ff6f8a7144339ae040f8ac081c80d49c0a8ce04501030000140a428d482dfa01c0c049da031000580613964114a2315070400c,
0x13e8c8009894cd0f5b8dd4c8000140a01d732a8ed4ccdd4250f4fdd740a097545b750354d0131941007205145d3048000140a3610a01dd95cdfb730a7500e670cec1687d258960401c140eb74c1207caa2980828c25738b200005360d42b5d9274c828402734b39b8327101319605144a6020a3095ce2c9cc190d225dff9b4ac,
0x1145fb08a040f81304cac080000140a4280700e0b8026f095ce204a21bdd30481e508a60d09c0f500044cf0fc52300ac080000140a360d401c0376543505f5428644209625812088502a6010dc211eca2020a7501cd2cca01d1fe279045e9680bdfa0309c0f500044cf0fcac080aa3b5721600c33c000140a3610a418d401dd9,
0x1000050280778db3031d9505f5428649c09625a084fc503ad0e4cca01d172161680bc000140a01c02078dc04cfa03671045010f4cf0a8000140a01c9c19c2a33811275424040c07c6f7ec5b28c37815d68026f8280e4402b37c0976543148c03641a42c0a41c06354142b0200016e5a8050280700cd00a8ce0449d0d101030a7,
0x1145d3048a60641f2a853184ac0809c19c0089c05028d84290635007008a29cc82578ee4b0cb3ea7102400031d96c8ae0909a6d0362e8b03b45a79d0b7890518544199310483e375098280e75d7b4402b0ad2b37c090447e7643f72035338117edd82b02027067002270140a360d401c02079d2811009c9d73a52c211c7534e2,
0x102410255d90fdc80d4ce045fb760ac0809c19c211eca7146045f40089c05028d8428d401c02801ce4027404c120fa0a039100acdf025d90fcce04501031fb5f0ac080000140a360d401e008117d0881319400802047ed7c4315f208c82cd2c32dcc500a01d00900172161680bc0c33dd8024de0ad1103a0b16dfa031009ca05,
0x17f89e4b0cb2a8ed4117a024005c8585a02f030cf760093782b4440e82c13048227e80c402740847b29c518117d73c258043728a732706700cd03641a42c0a41c06354140016e5aa270140a01cd1399c33b05a1f4c943096259cc1915f208502a4d225d2c32caa3b5052780900172161680bdff2140c7681304e0a039100acdf,
0x15bc0b5ac07002378ce270167c16e052d20a038d80fd109d56f02cce035d8024ac0e4de008008dc0502dfb01cd45fc0e82c13441db04822350258043700233015fb73c07418a37744e288c541c10351720016e5a80502c062d4408297e01cd141c0642c0a5bc0b002375aa270140a9d90a7d1413ecee258961910857c82140a9,
0x11c5cf010d5604a34360a600de008ce0356f02c008de330100702e7727ca60220416c9c0f5fa03100058ac24d641151076c0c0e0a3434005ba330100702e0b35581089fa0301304d0005a010dd64115070400c0e0d40556b01c008cc0401c0b82ca3435dd288c541c103517f018b5738c476009720357e9dc378023380d02a76,
0x10245442c24360713380d378022b88629c2c5bc0b002370100602e0b289ce525d082c407ecc83541441c0642c0a5bc0b002375a8040180a5227a338c68103e2709404e797245282a7873c0474c05354143641a02e775bc0b5ac07002378cc0401d8327ca60220416cac24c9c0f5fa031100610005974099641140c00409150d8,
0x128c3129c2c829800294801d830167c5bc0b5ac07002378ce27a0d6612ce31f14721c756a50e2e44408d460449c3a84b6c4e1068607601b790992dce9008572b408178ad3a12622066270287e27b7890579d0b42182400163f8303b01e199451854453cea535cf5b1df590455885954053801de0483e7ec5b030014184081429,
0x1208c89f95e5d1d806cad021d3014a03309c0a0d9091ff215fb0881304cdc4e50432900058f45cd0a1020107c0900172161680bd64115584e1070400c0e0d4011ce524a30c4a70b20a600de0080a5216f02d6b01c008de33018049fc0574a7d27028364247fc857ec2204c1340016428408041f5904541c10030383500473949,
0x1429063500282dfaa04d2489e1551872f98623185140eb28074024005a02f031d96e1e06c8ae0909a6d0362e8b03b45a7890579d0b19945185440483e8017d0447e8145174c122985707caa2706772035338114040c000070140a3610a3500282dfa28a80101070190b0280b2d60a5f8049fd6f02d6b01c008de33019e26112d,
0x18c41543c824b1845790c024000000a034c91702204c13805d68105b7ea813641a42c0a41c063541400cd00016e5a8070140a82cb6349227855461cbe619b83bc8c6145a1f4502a5cc190aa3b4d225c0900172161680bc211ed052780c768a7049ff2141304c10255d214a010ddcf094a2a01c80d4ce045010300001c05028d8,
0x1310d45fdd8025c80d5fa770de008ce0356b01c0460c06788008de3302e846302762c11271cf094a215dc33b0a750096a09bc629cd2ccfa624c252ca01d1fa030c91700900172161680bd26529000440c33ccf0fdd8024de0ad1103a0b2d8ac0809c19c03340d5051070190b028d9068005b96a01c058800aa15881b8f000226,
0x1024de0ad1103a0b2d803342273456b79233280d90690b0296f02c9c19cac080008dc070140a351067994c0ede30550f8c07734c64734b3280743245c024005a02f4d876030cf760093782b4440e8828582cb62b0202706700cd03541441c0642c0a3641a02e8401183019e289e835ac075bc0b002378cca0774a231507041ce,
0x1080d90696f02d721600c004008dc0801c057249d7340aa2a8728c25419e60023701c05029cf35289258502a4973b0211edc2398030d05a1f4a704810255d214800015c9275cd360ad320ab73a88a18701e0008f632054337943d0c8008ca31050887943d0c81543e301dcd3191cd2cca01d0c917009001680bd361d80c33dd8,
0x1028d51042204c138043741c105ac634e087350152880829c9f8105b2b0938280e2703d7e80c4401840016590455d026030010016e020070100b79c2204c138058d5ac634e0873517f8280e7e80c440184001602a8a730642702a72035590455d0260300100237020cf34c070168b18d3821d6a050d4a25cea20aa3b4c9170ac,
0x15bc0b4994a01d8e338438b45d0f4324c842348778c4888cca04d8760300100237050080100aa38801528c001bd6c8117b88347175539700300100008028b9284e61687d04107001c2739cd3c52f28c1573c043544129c2774c05378c23641a02de70168b5bc0b5d0260300100237020cf34c07638634e0875a8140300100008,
0x1030010023705008012925260a5d8a3055cf0116b7bc008dc0d0180402cd4a3d8b0998c045ee6cc3b2e4a16f28d245ce075cd140af28068734f13094b8854c0eded8a5ec4bdeb581ea3f1e97d9e8199450483e008578297127070801de7245228c1573c0425d3070cc3419e48142929c2774c05354413245c5a94842c0a3641a,
0x1178874e463351725a8b5030010016e020060140b7c5844b48232137579740401c7601b2b408280cc2702874c057fc857ec223642404c13428408041f28c318297641c105ac634e0873528f37139410ca400163d17329c2c3780202a8e5bc0b56138590455a02f5c85801d8e338438b45d0f4324c842348778c4888cca04d876,
0x119e94594030d052064ac1560b2888f654f3535576512464e1e64838225e619a18644ec2c0bb1a8891a487299100adb2200df024544edd9310102551e6400c004b928400050080180571c9b7249d028a6811cea4d0b185440483e7ec5b0020479e0b288e3068601298f0085e0009b29886224695e41b7c04d5a8002988622402,
0x1351c627404a4807638d21dcce10ccc445361d932109304400c0056f02e312222b34e2d1743d0ca33280008dc1402112268252b8117b9b3298861a5bc628881a9b40d8c252cba64621532192243b7b43964a297b21f64d2f7ad25651607a956534fc7a4f2a45f67a1eca411e641265280c004b928400050080180526c0a29813,
0x174c050157e82e968142929c463645451d2746d13534e253c3a5ac1d5904d034004cc6b8b45d0f4328cca002112002370500642a9e2645ea540076de404d15525cf010a30c4052d4d50400a019061016f02c008dd6a0190a82e965160004c67a50120fa0a31cad020a3095cea4e050a4a7118d51050b0280b7c49c0a9c80d49a,
0x12189b358443a8f32e0750014e0180b010873569c0b69b04d157944b3ac442e03b769f36c880380f215135510a76a14744d4e1f561835960669a0ddf278d261fe99855143a4e92c6982d8e16ae976c13c15cfd170910401c7601b1312a2b40800857270287ed7c8041f41c10350047387128c31400162b886378023380d02948,
0x1378023380d0280a42a9e5bc0b3645453c3a5ac1d58856034004c46c8acd30f4328cca002112002370500665e9d0cd6b002007e4122293b154800401c7601b2b47c08462130840085e220476d4b7000df2ec04299d2219c76c9f4268252b8112ac00749b26d4b7070112add806db411cad064891a4533340037cbb010a6289d2,
0x16cc3b29c2774c05015e63541441c062e570002373614e5a80726c0a660c25d0a837d2f338c6270947245229c2774c0528c1573c04014d435414330c902c303fd16000d85a96301c9a53cad17c990488a7944b3ac442e03b6c9f47e0727193a26cd621cd58041f41c10350047387174c053309b28c313f83029c2c014b52e821,
0x13851f1b5b04f2192245c245e53043964810070eb1121fa7dd806cb81d4ad020863591b44cde008ba0849c0f50005964135331ae2d1740a6614f0e89a53d6b075621580d001311b22b34c3d0ca332800665dd3014a709cd915008448008dc14010a2a807128c1573c04000d833cdf010d413cb02ec473b4b1224696d4b721c75,
0x13380d378022e8217e0983f8300299853c3a2694f364545ac1d58856034004c46c8acd30f4328cca002112019970023705004a844c5441e47c6d3b4b186489224690e51821cc185cd73ac444751753c3a03400000140240726c0b299e52e5f51cc2f33813455da664e03c94429d1353a0d659e6168377c8ec07a1545150130b6,
0x10d8d42b1d8025c80d5c627404a85f8260cc26cfe0c0ba084de008ce0340a6609a53c0665d621596b0754f0e8d9151311b00d0000844a2b34c3d0c8150ce33280008f63717d3b154800419a001c76d5b24649a094ae001b56c81066847224696d4b721c756cc3b2e5f579099178ad0488a8043728aa041c103504f29c2774c05,
0x128a0a039e616a052d110060ec0796f295740995014d3c3600c004097d806418e93a4b64f5b0518d80488441022439d20707c381a84d8ac0e5d8024ae218de0094d67000854052181029c0b675134691403400002152dc097daa30fea28dc5f0023d0502d070111f9d3048a61a48766db2465e42645e2b41222a01634881a9b4,
0x1724fe41c060a5f802d9d71ea529869850d91c0785ac078c8338b4791ac3c8dc5f0502d335f70023d89c05218890409ba98e3068601298f000862249b00d9e38c1a1804a63c02468a3094d50500b675ce390285dca61a5c62749a35214364701e16b01e320cc140b4008f40521889040cd7dea412cfb07caa0008626ca20091a,
0x11a08b7e07201d168a9113f8c902400588594c110000153309a02906036a964c09001256500c7e40087d57540c9588593fc720300f7e48a5b80a04c13428408041f828c701c20000053309a029062b1fa178030d0ac0e49c0a8a7674de008ce0340085405218890400ba9c43024004c8420300f5b8d10184e2891a00d9e33c35,
0x123d9542c0a3641a01cd141c060016a89c05225d3028f25b9fd6f407344e35896f03d4749c0daa47eaa04c5e41b7c003300535448f744c17ecac7e9070180ba9c9ba98cd7ddba5e02426a143656b01e320cd575421e46c701e0140b5b40d8881a8008f627014862ec107f07f53c833a84b470da790998588c178ad0488a8041f,
0x1218de0080aaa9d22ac107f0881a9b40d94d67214364701e0140b4008f627014862edff7e8cd350ad0d0021789b1a49c0a8a7048ce10cd936009001321093d2940c03d6e7f4f3535070196b01e320ce2d1e46b0f23717d575421e46c701e0140b4881a9d22adb40d8107f0008f627014862ec0aaa8192b0c714d5182c4029c12,
0x142c0a01cd15bc0f034db41c063a52c02c215ac078c8338648d1ac3c8dc5f5359c850d91c0780502d0023d89c052e9fe644090011e64000860ba034db2956e0913c360d80490a144a61a60428a0a0389a459e616910060fe0c0ec07974099621655014c0c00406418097d8e93a4b64f5b04f0844105c2447c380ac0e5d8024ae,
0x104c65814b47e80c7985a6a136360ac3b01e40016018b52b886378023380d02aab5404c5904d47c6d4cc6b35438020015bc0f53c3a5ac078c8338b4798648d1ac3c8dc5f0502d6d036219ff2e9fe0023d89c05032ac3cc07344eb1fd4f0e96f03c005aa27014870300aaac114042833c2a274e52b0c782c4029c46215067ecc8,
0x14f4a53349d5b9fd71d19748b76cca63cd4d2e4a102d52024004c110032ac219ff2206a6d0362e9fe5ac078c83355d508791b1c0780502d0023d89c05808ce0b87304d15769997985a018f33ac442e0a67959b6c9197189d3309b380f253cea3b01e5112e5405358859000056d4870340b54935154800419a6cd9b790ce0b873,
0x15b82c3602702400000040340b018a78051a00d9e000862888926eae468a34340367a0a0389a458882c4008cc042180b3b4ff44407abcce0b87304d15794c1769997985a3ac44018d5380f23b01e53c83028a1471752e0755112e5405302400000040348754c7f53c833a8f3470da01da08588c29c124299f1a08b364d88a911,
0x112ceb110b80edb2465c64e9f81c8000100b538ff334066d5e7269542b45f264007e5e404cb804c1222a0107d07040d4011ce6860a155d806cad1f0211884c21002179c64e9f81c89bab8de008a30c4005a8042180b3fccd4440629889689770a6ad0449c734b2001c7765ce684d8362004f4a5024000000d02d6f370a54f0d8,
0x101e320ce2d1e6192346b0f23717e1c4700580a26620140b4008f46f036b42953c3616e06809000000340a3648e0a6042890b0920a154d8014ad065d2358533349a551e6199b411c896896f370a7804a30c407abd10060cc26cfe0c14f3a8ec078de0096b01d5014d62165740988754c008cc04034bb02e033382e1cc132e1e5,
0x13500a6905582c404402b01cc25d0a837c1b0000402906429d82b2b025d05330d31a0a12bc51479ff2141a1801304c0215e0a5c60107c8811c9c1c007309b52ddc9148df13ca709dd3014d9239cd3c48d68dc330ca3055cf011b30ecbf61cc9170d505107018b92840b80d55348ce10d22474ba36c0900174099680bd321096b,
0x12bc00011ce288826c0df2bca600ca181d1e140af0686000955282b1220b100004030a2230967300b3b407adceb1449607caa000a2258a1009553a1375b169328d31a10574c08004000100c7300b01ca0ac4287ecc84001101c9433c4f27408379b62b2b0764817245229c2774c0542c0a3641a41c0673c0428c150016a0116e,
0x1029a4734f16c4e15404c20e0625d3070cc3235a328c1573c042dd1447c6d2d6b6326052fd1f35438020015bc0f46d13466b5036b401602899888711c84a04850d91c0785ac078c8338648d1ac3c8dc5f0502d0023d1bcf53a1375b169acc08004000300b348b95182243811271d806da851cad0647d584531bc19ac81e3d050,
0x1aece70085729c9f8120b2a96e8213f7e80c2703d0000402d6e2890f40407831d50d53404c65001fb8260482e0a20e0929c2c378022b8860000402d4a5b9ce289b028406ae8eb145c007caa00e07001ce288046c0df2bca12988282ab839a082d2060000402d4a01883826070095528068348b929c2c01eb73b01e2b88637802,
0x16e0ef764b21687d0410773068286ba29c2c8142901e0c3b01e40016439a642c2423eb96c4e15404c5904d5c9033604f28c1573c04305ba2dd1447c6d4cc6b505a5348b935438020015bc0f495b9554dd46d1352d6d036032e821378023380d8c833850d98791b1c0788b4798648d1ac3c8dc5f8ecf60502d1bcf50023d0100b,
0x15edd65a42b4acab39c114dc025549c1c0a01a1c9149cd3c4a709dd3014974c1c330cce10cdc3e4d21dcd9238c917009001403e1361d9321080c03d6e690a3055cf010d50500baed6b01e320ce2d1e46b0f23717e3b3da313c0140b46f3d4008f40423c730bd567986604c657acba225517e8283c4f714819274082f9202b01b,
0x14c8df2b0ce10cdc3e4ba36c09001403e13210a2d1e6192346b0f23717e3b3d86f3d507018d50516b01e320cc140b4d91b80423d6f69c008f40a2980daf05700ce72702a2a93228c4e33843370f901da002400500f84c8424299f0300f8b4791ac3c8dc5f8ecf61bcf541c065ac078c8330502d3646e0108f0023d028a65bda7,
0x182c407ecc801e0d28ebe42c0a5bda70108f41c065ac078c8330502d0023d028a6838082b0202706700005028a6288078342b4440e37c0982cb6766bd0184e41c06354145ac078c833305fb55d508791b1c0780502d3646e0108f5bda75a1bf3c521554dd036bc0023d028a628ebe03a0b2d806138a215c0339d100ac9c0a8aa,
0x1760090108f37802029570023d74ac10acdf02511039d933e0b2d8061190b028d90696f03c0dafca6838d5051070196b01e320cc140b40423c008f40a55d7b0ad2b0447e720357590974c1233843370f93648e02400500f84c8428b4791ac3c8dc5f8ecf60502d1bcf50108f29a0e0023d0280dafc114042833c2a274082b0c7,
0x1378023380d029570108f8c8330023d056c328a052d20a039e6168067c510060ec0796f37009001740995014c0cb000423c0a55c008f4d9b0a0b7e80c8213f40016439a65904d5c903814b44cc6b505a5018b5020015bc0f5ac078c8338b4791ac3c8dc5f8ecf60502d1bcf50108f029570023d3640cb001c0447e720353380d,
0x14d8e84c0565a4ca58c304149e3fc987fc857e48a04c138280e440185d09250cbb8058d018b58cc38020015ac1d47517035522185e00c34350ac2206a6d0362b0392702a5be002e821378023380d3646e8f417000052980b37ac30502d0023d05d522185e0303800c34350ac29c12366c274ac12206a6d0362b0392702a2e821,
0x10a0a3139fb32107018002980a5b8ad404065aace045010a0cf0a89d020ac31dfb3220b100a313807b11070196b0750b0280b37800014a65b80c8442b37c094440e7658982cb600cd03646e42c0a3ecee3250c57e0f41c063541402cde5ac1d000052996e03007b10d78588c2e0a61a08b6c919050887189d8c1a8331c88a86c,
0x112c873cc83820eb1fce0494e7b1d4f20caf4d94bb191c369a943918b16162302351a128106822db14f46e3c014220b772a2a446301dd1b590cd274d31914c4b1c768411271cd2c8e8419cf094030d084394a2021444b930441361d96c77cd51040b379d8024ac0e4de12542120090023d05c00014a60340681232276cf0209c,
0x121cf37acba3ac7f3c52153c83554d2470da4891d8588c8711c1a08b1b8f0050888a9118c0773349d34c6471da1734b273c254c1104d8763544102cde760093784950848024008f417000052980d01a322701228ed02c0ed198bb1a8000140a019e6222104d034b2c1345602725da7cd08b287d58cd7b244b3eca54a419b21e5,
0x125def04ad448555348f02e922475ea55a1c4702e1cc6e3c014221e6842301dc89210d34f84d188a13d0201f01f1bc02184a3b4013195fa0a09db3e3301d6ab3a050a50b029361d85206500044cf0fcd91b8ac0e4d51040b379d8024de12542120090000c8463d05c00014a65b806b46cd1308407acc0085e2221079c730bd56,
0x12a411270d3191045e8211edcf095cd2cdfa0300350caa3b4a2834a01d09c19c06b4500044cf0fcac0e5d8024d5104de124c9170090014212172161680bd361d9584e1265280c8450b028d91b80b37a3d05c00014a65bad532e2643d2d208142215e3ba3301cfa4296a019f472d060dc307320008809000000280d01ca37ee31,
0x141c065ac078c8320f05d054a38b043400111481933c3f2b03976009354413784901da002400508484c842588594299f8dc0b0300f5bad502cde3646e8f4170000529ad60f06a1e4008da2d054a35303b78c1543e2732d2d2095e3b8fa429f45046442012b51eeb4e2052cf4b48c3629bd6302762dc33b09625a301ddfe27850,
0x1470da859180e089054a38dc0b8b0434c84233c3f2b03935441860db2ec366d4ab0401c7600937849508480240074c122987a3648e02cdc0300f8f417000055bc0600edbb5800014a61e8da47483859185387f0e0893a84b860db790b82ec6a7e072224843f8c91346204822334d40807c7e82826ccd00861274088041f28c4e,
0x125cec3245c708e6169020401c74c122987a75909370f9500f88eda90fd58054a38dc0b8b0434c84233c3f3648e2b0393544102cdc760093784950848024000300f8f417000055bc06b70b8048227e0727e8283f8c927542334d407c6f26ccd148c05885928c2573881400118041f41c065ac078c8320f05d7944b3ac7f53c83,
0x1124d9238c91700b3700900142121403e1680bd3210a3702c0c03ca61ea3d05c000156f2f0b8048857e0727f8cc3f8c941097334d434d3e26d1a2855500edb7944b8041f588595a02f28c257388141c065ac078c8320f05d3ac7f53c83470da859180e089860db2ec366d4ab21ca62e4a16c880152da742d935ad84ead78d612,
0x157e0f3641a018462987a42c0a5bcbc0000502802032dd031fb50100045cd2cccf0fdd8024de124c91714212172160d51040c004d90689c19cac08006118a61e90b0296f2f23d05c000140a008a1022de2cc0350ca01d09c19c06b71cc7505a409d6424dc3e63b6a43f5601528e2c10ccf0fc10070ac0e5d8025d3048d5104de,
0x1749598f4170000501c03b801c0447e720353380d7600937802029220000574959025d950cde124d521c09001421213918c0c0756a34002b7c061190b028d9068a61e96f2f23d05c000140a48ade28074024005a02f032dd018462987a42c0a5bcbc0000502802b7c2b37c094440e7658982cb63541441c063250c3ecee5ac1d,
0x1151432ec0d001ce311d8024de009c80d4ce036052d16f2f00a488d8048a61e9d256403b823d05c00014076e409b883e04c138280e440185d09250cbb8056f020015ac1d03552218e32886f068601296607942148c02702a2b0391f0e02b8866d0362206a2e821738c47600937802720353380d814b45bcbc02922360122987a,
0x1b86052d16f2f1b40d8ba0840a488d8048a61e9d25640001407b8de00909a001b56e01084ca28280e7985a440183b01e5d026540530000b01e04036e147e1c6a8be618382241528c8c616181b62c1ac503ad1e131321341f2a95107965058a35bced169010320004de7289fb16c120fa0a03910060a04f974248d22e56b07637,
0x12b05582c4041c103500473ae5280684401829c2c28c31348b920e092b8863780242c240281a52d6d5ac1d5bc0f5d0920340050cbb014038f4170000602411730d9bb2e46c20a17501014030001137caf208a2298a173ae511807b8d0b090d8049d25640a4896f2f0a61e800014033bc5a1f41084dcc191b9b88d22e4080040d,
0x10205a408dcba5b56f1d3ba09c1c1d6b9c57b9955374ce034de008ba084a30c56b074a70b16f03d1006174249432ec0a2900d0000500e3d05c0001809045c8bada4354145ac1d5bc0f014030000c028a440d41705734e4dd5a4ab39c0215c9c1c0a30c4ce0356b0740d0000500c0001809758a67200bb9cf407c6f0086114819,
0x15941640428274082b0557ed7c82c408041f41c108cc3828c315ac1d29c2c440185d09250cbb8dc548142942c245bc0f028a4034008f4170140300006024d9355ab43c14222306a1363a16932905330a12bdff214514781304c8d56a0107cf13dd07042330e0be48227814d413c1a1820a155b83bcc84dc8811cd9ba80215cad,
0x122484134620807c00861148192b01b764b273c04355ab7acba3c4f78751f2f9206e0ef1687d81429732ec8dc5442c24360057487e722eb554dd3780228c315ac1d29c2c5bc0f028a40340001403000060241148c890e5aa0021c864146b10b185c204a14002047a9e756c730bd56001ea79c12850320f05d054a38b06b4c84d,
0x136424748d642829269548115b79866225a23309b3f830588564c46c8ac8b1a48c85cd72e03b6d2ed6c8ae091ae6e1ad2355a7acba3c4f747517554dd378022e82121cd553c3a28c315ac1d29c2c5bc0f440185d09250cbb028a40340004523014038f41700006024153b4bfbb88d1ac3c051ac8606d4784c5441e3b46679d5b,
0x13b6ee475174f4ff3380d378022e82121cd553c3a28c315ac1d29c2c5bc0f028a403400045232f9af014030000602415855ab36005350047481c739077601b730682b47c284af084621451e13084068600085e220476d613235a36e520378022e821348b921cd553c3a29c2c5bc0f028a403400045230140300006024be6bc05,
0x12e82121cd528c315ac1d29c2c5bc0f7acba056157944b3ac4453c3a2e03b6c8ae091ae045236e1ad2355a3c4f7554dd028a4034002f9af0140300006025e7bc4b80488a7e0723f8308041f5885641c1026cd64c46c3504f74c058ac8b365007944b1a48c8d83c3ac4485cd71a88d2e03b8606d6c99a4784c6d0475441e226ef,
0x1478535441a1800217888199e7bc4ec079501311f1b6196b0158548f654f3bc0c06edba5e0246b9b86b48d568f13de1d47cbe6bc1148ca70b087354d22e4de0080a2916f03d577e5553754f0e80d0000500c000180937c6c4c0568acd358c300f4323fc728cc3826cd63504f74c0536424428297e4b88115b04a143380d37802,
0x1804d809c0c0040937c0500c00018a75708174c0573c043648e3544102ef27601b2b47c08462130840085e21d53378495084803001024df014038f41700006224a6574874e463351ef5a9a23309b3f83044018588595d02621d5303001024df0140300006224a602ef26acd8014d4011d2071ce2c9cc1a1d806ca12bcad06451,
0x10c0ec0794f3a8ba084ce0355014d621648754cde125421200c0040937c89574a7571d3014d96c00500e3d05c000180b858634e0875a83135015288cd148192b05582ca226954814297986642c246d0473309b3f8303b01e53cea440185bcdc2e8210288e54053588595d02603001024df2255d29d5c0140300006365b02380b,
0x18c8320f05d8b0434c8427e82840011274c633c4f860db2ec472255d6d4b76cc3b2e4a17f8cc410975a02f34c68734f170cc33245c284f407c6f0086128c151481929d5c2b01b3784950848030017648174c05365b073c0435441024df02e16014038f41700006052f30c4a23596b18c9a5513821de6199b411cd413ccc26cfe,
0x11b8f05bc0b8c0778d8a3052f334c68284f407c6f0086179866148193b0b02b01b2ec47734f18b043764816d4b770cc333c4f28c1573c046cc3b3245c354412e4a102e1674c05365b02255d29d5c37849508484d8764c84203001024df014038f4170000612908195d27acba048223c5218041f554d241c064891d5ac07871ac,
0x10040d08c000205003c0d08c005bcbd0740d08c005ad5e0e80d08c0053efe45c0d08c00475b13880d08c005371bbd40d08c004572579d6f3700abd0090000500c0612800034232509d319c9149d3014cf13dcf010d9238d5104de1240900142120061280500e3d05c000340abd1213c0ba554d27a95b4891d814298711c42c0a,
0x1475b1034230282e0184a828902b0be3795f339245ad5e5bcbd000d82761924c061291085c002b0be038061291085c00828900600a0b974bdc00442172480d08d43bd8005d2f72e40d08c0a0b80034b160840a0b8002ea182180a0b8002bb1d0080a0b8003795f0340a0b800339242ee3d05c081400050ef62900d08c000282e,
0x13795f339242b0be000d858ef87d0871d5b30eca709dc67e0283f8111f9d3015c81c09d864de57cba8600500cce49000360b8be4472245e6d4b721c756cc3b2e4d78588c1a08b050888a86c8c1a84c0564d8e858c305a4ca3fc984149e7e48a7fc8504c138043700c342880874c0529c278cd8141c103504f014032ea1802050,
0x115008140d8bec008de1b1743d0c815bea2c1ad3213565059010f49d86633604d413c081400d08c0a0b8061296f2f40500e0a240de57cce49000362fb22c692321735cb8be62a1b13015963be00d08c081411d6c40036015be88a04c13804377e098288cd3f8302694f1481929c2741c103504f828900184a0282e5ad5e01403,
0x12c5e6168ec079501311f1b619224081400d08d6f2f60a2400500c0a0b806128ac2f800050388682204cb880437795f541c102e07535015218697e80c28a0c7e09826916400163f8305904d588564cc6b4c46c8b45d8acd3439a65c903505a58eda90fd580184a0282e020505ad5e014035bcbd034238f41700014224a60f2fc,
0x1608e03c89c0f5fa03150131621596c8754429d000591f1b5311b13b8711353964136192362b22e35c060dc01331ac6b0f0692322d28c14bfc061280a0b96b5794fbf80500cac2f96f2f60a2400d08c081423786c0085b03bf40085814bfe1a0e51800216052fd188201f04c21002184a3436320c83cbf052064a727e0428888,
0x103150131000591f1b56413619235331ac6b0f22d28cac2f8875800500d6f2f40a0b80612a0a2400d08c081423786c00054bf1d40500cb987c0021d600ec0500cb987c006cf2935d1d6c40814216c0c002e61f088132e2010dde530507040eb110d4054b81d4a202086c08a727c882c5f8260a48787c3ea0416cec078fe0c108,
0x12b0be2922021d600009d29b0c8780612908c2c00292206080a0b96cc28004230b4800500cbfc24006e7158740d08d3bc20005b30a47c0d08e1cc1c002ff098700814235c18004ef086a8152fc38c140087307848152fc3fc10008d706868152fc000e3055623d05c152fc000ff040d002178a727c882c60416cec0789c0f5fa,
0x1292202b0be000a6c5c040140335712001cfc510d82890014030282e0184a8ca21000a3c4c38034238ca21000d5c4832054bf0f311002328845d054bf8b3100003cc446b020504cb0f0022cc404d034235970e00132c3c160282e4070d00165c3b0c29c9f8105b2703d7e80c014035bcbd0282e828900184a00101c352900c34,
0x10184a1f623000e1c790421d602b0be2171c0007d88ce93a1d72d92d0282e5371b78b1a0140300085c710504a2219b19001e2c69318289004a2200066c643e8289081718000128889f0282e5bcbd0140329b1700205c607d7306816cef284f40409507c6f7207000929274081481934b16014036e71573f1428f133392421d60,
0x1cb1abcac1189422ca800cb50e6a2240462500022ca935154806a2246cf290001189728014032c727001abcaf26457250205083b24000b1c9f23054bf0db220020ec9196054bf8332100036c894e0205044b200020cc84a7034235171f00112c80f20282e3871e00145c7d472bb1d014031f623001a8890fa]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat4 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨4, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨4, by omega⟩)) c4_K 10 c4_P (by decide +kernel)

def c5_Kw : List Nat := [
0x10031500000000000026100000000000000000000000005a4000000070e42000008b2dc00000000000000000000001ea7175a00000a5800000008429d6580000000500c50000000000b6ab9002122d8750000055800000006f1d4a500000000a4e95cb80000000853690000000000000000000000000a0800002e083a0f00000,
0x12a80000301001d5000000000000270000dc85ea2a680035800734000000078c0000213000fc2ac0089c008af4a748004f800aa400c000000000a6400de0000012e00166000538469700000001c1a9d94000000000000000000006f4000000022562000000000000000152e7000004691b0011d1551c00000000000000000000,
0x12e04d13800000000f48c904000000087f450001506009000003c400000003089b74c0000000b24f27000000000cb5950000000000002ffa0c0000000000000019d405d800000000e70029b000fdd852300000002d68540039b60002c4000003fac56faeba9900baa980000000000003120035e002450031a000000000071000,
0x17ec000000000179002cc000a00b812c1000000925b094002e600000b5c00000000d000d7c000580800000b18000000013000002e90dc1b000350a41cb924f00000000000000000000d77130000000000d6646000000000000000000001c400000000e013002db8a22d000000000000000000000011026930000006fc00a8400,
0x100000001fc001ba549b100000000a1d529e00120002ac00000002f972c0070800003030035551b773fc00000ba002a40023d00000001ca0015c002440030992400000004fe7f5bf270033f00000df000ca00000000001705a800788001ac002f8007940000000ccd7c00065438004600058e1ab340071800000000000000000,
0x1120b100000000008f000000000035c3b80000000000007a4000000000000000000024a3a600003296a4b0002340033d0000000000000000026d0014242800000005140000000550ad71c000000032cdf9000000000dd33e000d3190670000089800000006253467800000008a906ab4000000066a4d00000000000000000000,
0x10036f003575d4007d4003a18d3e000cea20001a18880075800001ce000caa9400520002f00021c0079000000000021d0005054000878005280099c004080094800aec00000008c40082800001da001320005f1619700000000e320a9f0000000000be800000001470d000001001900000960000000047c000000017049000d5,
0x1001412bd780000045800000004a5281a80000000364c49980000000c22d9000680cc7a00000324000000054d074dc00000005dab759c0000000864f60000000000bfa23a100000000001dc000b5611550000000022abea8000eb001c80023a00000ababc66000b3ac3002c116c002ec00000990021600346001b387218bbd49,
0x155c0056a5f6925dbf40089400e200077800001ac0008d0004b07430000000013c20df70000000000ce6d8000000b4000000025692001b269ddb0000009800000001e165000b91746e00000000006380000000003142cc000000000247dbb580000000000000000010d22800000003b25000269c99a000000000000000000174,
0x1ad0f70000000000001d09700000000e5232001613212d0000000084002b3000660010f002fc00336298002f40000204002c27300006800000390002a00372002ba000e00021b0030a001837d0004ac0013f414a80000000001df964005c40000187000854140023abd148003d000dcc00cec000016e00031330003c0009bc00,
0x100000034000000049080000a20d81f00000000006423b00000002033352700000000007b1e80000092c00000000010b15c00000005b5220033cc9633000009b0000000000172001992b9090000018800000005e8ef1dc00000004847b9cc00000008fc000003c0383f000003e80000000670c04500000000530005100000000,
0x10c805259f6106f8b5738220060b2568bd5910c0c0941e1b4288e40063d260009e79f567ad0c9200036c5618e3067e685ce6b001085dc8129c6145447180458fa72994461e40a260f931d4b44d36369433a9cf000007765ba052c6007e000d202c2400000000e427c970000000000cdefb0000001c0000000168590000056257,
0x4040080100c23]

noncomputable def c5_K : List Nat := unpack 10 c5_Kw

def c5_P : List Nat := [
0x1a580314800298ad148902d41ba540283c002248e14d3c0ed50024ed3491f19c080080d00c0002c072e88aa50188384b6ec03148536e8001f4ad21884740045d4d150c4a4445e02002034030000b01cde291605107d385b944cb402002034030000b01cae4760d0669300a92000841f4536ea91024004f48703005002375bc39,
0x184800749b5044733f05b4f410391af6fc8284c5064caa2442158403105bb6f88e4f1b405c5224088050ac27ca70cc0401c00360c02d0df2ecdd75dd3a6cfb09699001b56e8103921215e98001b56a811d9e970a5bd001ce734101f8405cce35053b43ce202002034030000b01cdc35dbc1321108210000a62b48900c4158420,
0x15053b02002034030000b01a0837116345740111165943128080080d00c0002c06828de214a019d62048750020478a0b4929d0d5c10020482c121d47406e9c1348800089238a6008b6654507001a2d400230ab2240358d94014176b93d6d473168fc0407274e9b000d8300b437cbb375d975eb0a682b39400765d20407285056,
0x13f45c398101c800749ce764a23f45c398101c9d8044ad240534f088021b534ca70548f2ddbb131cf069d301c05a7c00350c0360df2ed4c390111cc00749ba6d4d33f45c39810391cf12dbb6f8a24648e2d85224003104a70cdd21a088051b405cac27dd80b400360d4300df2ec05a7c7304072001d96d5d21a0e35c84043e9e,
0x1376a30ccfe002007fc122487e044737301b6d008284542244107c5300919148902b011764a229c1528c3673c1a74c07016a2000d4304df360bb34eb7a845d3f4101f9cf12ca24640310452240a70cdd21a1cc0a088051b405cac27dd80b5baa8000360d4304df2ecd3016a22856809d05351372e0080080d00c0002c07348d6,
0x1734a100810aa5644e442024005a87f03001002658cc0a1baa70fd970023d8d81407dbc13211082a6000a6224ab00c6b64c517082158400298ab258022c593145c20856100d632a89375cfc2200816ea56d473000bb37404748a67309623011bb6a41c0210023d8781551a150f4ba002328c4141253e190b904892002007d1ff,
0x1044a3001c2739cd0f51b07d1a1453f00d6328c4b2344d738fd6e0d5170e6168ff042aa28034730282a891220142b09f7602d6a100000d42bcdf2ecdd34cb42f80559c53078541485228c4b00aa97387e000d42d0056a4ad734a1042aa70c5a3fc00735c2044a384c5046c836fc1f469aeaa0a312c22595ce1f800350b4015a9,
0x1200f550527500080080d00c0002c07309388585c398006e9d9045028585c39810391b4021d8044892d4ad1481b6545314c504701e1500210ca006dcd0f4a30d9cf068970ddc30488d0f1bb1300559cc9224bf1a4b559a2639e1c2ee1240400055184892c024d4300af37cbb374d31bd6a46c1f4685170800258a22840210c7e,
0x10f48d0f0a30d9cf06910344970ddc30480559d74010c93a0bf718b5ab143070fb158f3184f11d8e750c080095f155571815517d4b508ba228de290ae4740d00de0715ea1a9f44f8009665193e458f00704c65374d434c0babeab0d5c100204824122f8b91953e001ff7d01340d68071c41411c00843000a2244a1258f466158,
0x107107030f3184080096b02d2d1895718123111193a4d2358ba228de290ae4740d00c00996599464f9163c01c1302f2e71c3fab8008f23b051c885c6bab4008da2d054ec2513d21c090016e1600c004009a4d9028a839011409b4021d8044892d4ad149bb1301b6545314cc1510504701e151ec5a40210c66280a006e0a15dcd,
0x103002000089a0046e8ac75c11ad2b2124bc002689bc160590204072760112b452008b614d3c220086d4d323cb76ec4c29c1574c07016b1000c02d0dd37cd82eee4ac1d65add80b40037cc02d0dd360bb016b13a86f5a8147223a209401017338d0f2060947c65abcc1510d547a00515ec5a466280dc35e0a15d103457401143,
0x114d3c220086d4d323cb76ec4c29c1574c07000089a0d8374c02ec04c2cbd0b86404d037f847798634101e3b03e98c3892d6d1e44e1d4a5058169b8234445e7d4e87adc6019993ed6c965213c52039eb357cda5544652cd94b0eb488d846218320122f88b2d194709c36e0d56b93d37c11168fc76502540455a01d5d02202c03,
0x152e050614d5290b1651aad96f0e614526363b07008414ad40b00c0c008000223d01a0b8b62886467514121d5e249201122050610748d6b109385910b166322e96f0e43c5223607c0b00c0c008000223d01a0b8b414ad5041e88305816002689426f541470e04f055460023d8661e5e9220ace5046b4758932ac6b2b452008b6,
0x105f0e8706b86e2d3b0008da190542e7286072412249fe11dfa3b5040790049a630a65f86a01478470650748e651fd6b109381dd6449568074090000c004000280781016355a12f81340e08205fe11d0e2590407a6d196630e1f53a079138fb5b2594855f3692c3ad6807572254090000c004000280705e0432653415e2490e9,
0x1118298c8499881e8c06d414d44d86c5a01d0240002c030000d05007058d253497538bf47106920ef85a1d108300e04f9283e0542e3b4d286079478785404502400030010000a01e36058ba88d470e04f0542e860792ed4c354773052887d274e442494a65a87f558ee991cb941041e8834787802400030010000a9bcdf36236,
0x15bc874f09402c03030020000844501365acae86c87c008961005620ae44706400992610592e3545a3f0101c9d624dd8044ab58cad1040266888021b53008b8788d0f1b922ca7055d301c00360bb37cdd2f8bc013061d04d2201bae0002988a22402669cc090fb04473001d26e1b5302b73014c000d82ecdf34cd41bc199946e,
0x157cda7d4a74b0eb5610702c03030020000805807824c96893e1911f002097d013538bb1b8980514d8c06d4d86c030020000805a1c01cd277ca51d16d0024b9a01704d235ac424191e4e07702c03030020000801e01354c25b15f368fa3a12c3ac0b00c0c00800020077d4c929dca181c904875814507e8ed828570183f42c59,
0x1230b9894433bc243ec41890eb66e492fcac27c88051b405e4373d4f25cde0bcba88d497391c41a3d08637aed1688a1653c715d06b8861088068735444ad420c57408a235cd295c95a5c6545c2294312f42d604280b00c0c00a5a4a800020050580704c4579621041d389415af56f0c56e04d4e7b9093d10894c841152996521,
0x13f00075dc2045d67543a68015af62467cc789dc1751d2394272a42a4892a67a235cd295c95a5c40b00c0c00a545c000020050580704dd77084579621042be1d01b74c4d22003104a70ccd92a2685426e08d1115e0b28067589e3674e952d4d5291a5d4b6749b074484740225947c671a8400ae6e4873c0e04b251af1b289a3f,
0x16908494908116bf3d54130c996f4db09ca9045d65610702c0303002000080141601c1375dc28d5d50e9a0056208462245dce521cf90a241008c8f92c3855176d7817d0d796be88d734a57256971951705112b02c03881774997630c996f4db8919f4a99e0300231e27705d409ca9045d6000080141601c1375dc2116bf70c5a,
0x153c973aa254715202c03030020000801de52e5106541a2d4504700028489230030a920554463c1c6488d802c03030020000801deb2fc7b1bcde0bcd51de3d07cba88d3910a370e56a1fcd92a16e16264066682f0460a44843a6207a6c2590511d0f205ff2e60947d6807572255420c40b00cd25340c008000201601c1305064,
0x12dd7e8743813c0086616050dc53c68b080085a3505581b04492f00099e68059845ec6172800811e704c3a542513ba6e08d57299116592449e0b8a21e5ea3c0bd420c5740880b00c0c008000221901a688b4deb297955ca63c9534912802c030300200008018c16aac00fd970542e002198d63669e26090fb001b26d4103159b,
0x12bcb837cd7360b63c9d108965001b06a410b25d1089650457c6c5d2212c61f19c6a100742c52b09f7602d000d72bcb837cd82d805b1e2a170e6001d96c0115f22a172c404072738a2001d96c1d25f4aa152c30407274c336ccf029890219d014dba000b836005764ad7447d212c652d4d528e88a51a5d40b00c0c0080002006,
0x10740b00c0c00800020d72bcb842807058df82cd5b3ca9099d40457c7022c760112562b2b4520756814c531411c07854008432801b7343d28c3673c1a000df31cd3011c2259b0351d83c8b75f8d90fcdeb2800020d72bcb88662d9a10a01ace2a8544b410b25a875c7d740ac045d95f487305b3269d301c85b21b13c405b1c00,
0x1602cc0b2cb001db788128b40736450748a2811247601178d9d2b4523a54b14c535354a0785400843469752801b2d8f17343d6c1d828c3673c1a25c3770c1202c0303002000084280737e0b31cc834cd4012345886628012249e3675fe11ce952d040794d52a630a51a5d447064b63ca651fcd91416b10a0130a04685381dd68,
0x10f8ed34806b3a555c6418c55b5c947771285cd1476d0b166691622c86e228860e8c16f0e46a872360ba181e5444ad1e1e1501155c8bd72255740880b00cd67693a8b8ae551125fe0d764c25dd265d80c00a2173469b3400020158d0b82ea3752d4d528e86751a5d40b00c0c008000200778cb778162198a004a2d0020b76de2,
0x10c5740880b00c0c008000201501e6837a543f45c398101f9cf12ca23d0971c1c28d4122fa05140d83c8b7781e2600a00d1cc0a1d65ac9043dd80b4048d0d5b3cd277cc968a1d30cc68cdda54608204dc38923118f88c8e04b10e25a0a15cde179541ea5777a3f2326d4391008e4e3cc455c041774492f26f058420c01704e4a,
0x10c25b428432356142cf35e6513b92e4315729a285d12449c700861e5181407e370e56e1626805a6e08d1117a3c0bcdf1bdcf069501155841d420c5740880b00c0c009d301ca70540002007058122ecd8010d3352d172c7a20c009be6405c2006446868009925f0593272e651b87a20c1605a3216a6e08c700851117a3c0bd42,
0x1535053515011568075420c40b00c0c008d58d80002007058122ecd834ad00a662078470650511e651fdff2496b10a01309381dd680740b00c0c008000200705812356360a8a006c022d9cd0f488021c3049b5300c929c8f2dc8d0f1b922df45b8c1510bf1ec305bdec785ea2f5ee4242e190f4421e618e53210ec0f8454aa4b,
0x10d1cc0a0df1bc04b44d2b41501155841d420c5740880b00c0c008d58d80002007058122ecd8b4c7406cc41348800c2a2344d29c336e0d574873168ff000d8015cd285b5224be0449b5e4f251157299ec785244a02e190c0531e618cde0bcec0fa3d0864b0c071168433ce331ba4f1ea6406555118460a52230e6207a1c77c14,
0x10593c252692a1740880b00c0c008000200705812366d21c0963d1c22a4a312c2636dce1f81126cc929df45b8bf1ec9043dbc264305bdea2f4c2505ee4242e190f4421e618e53210ec0f8454aa4b0c25b428432356142e513b92e4315729a285d12449c700861e5181407e370e56e1626805a6e08d1117a3c0bc88051b405ca0,
0x17387e0449b561075722f59a385a01d4fad45083102c03030020488e6d017220142e89c73028280340000801c1636015014d32fadcb4cd9b48ba27000020070581223a378d581050dc2e55285d0647497538bf920ef108309283e3b4d286079478785404502c03030020000801c162e89c1d6051420a15d0b1651008d6f21e6f,
0x122e403e2323d1082f63f95dde94c84324a73be3e1152a7a1e47d10354e3d96d0a18a3c7f847482d85850b7f23b4101e869e34b90c40a3a98c291b2398a1749852e11c198e2d71c0219947f36ed68f02f5ac42756d537c2d4e0770ace5764683504b74c332891a298880791b130741453f06cc400c2a2344d6e1cc6d9e2090fb,
0x11b4d3b7488051b405d444ad361b168075420c40b00c0c008ba270122380002007058d8054059082f37c6f8f421354771c45a4e4428cc6e5a87f99019118299881e414477fcb91946a7ac7b2fadc5a01d5083102c03030022e89c0488e0000801c1636015014d3b7470708a925a41098db072db252da6f09913ed931a3330941,
0x19881e1b898414d48c06d5112b4d86c5a01d5083102c03030022e89c0488e0000801c1605404748a6349e54b4552a810315b33c08674c1a1d0b94404d22003105e4434a70cda84005e5e1d21a0ae6e5da544ac27dd80b4e04b0de0be3f2323d0844168c7116a453da331b94b36664065183d4460a612406620786e2610535230,
0x13506f589e65a01d02c03030022e89c0488e349e574c0729c15016420000801c163601537ede1d01b74c4d2200029886224022ac73040c56d0086cc9a224412e510009197910d14890179782b01176951764a23812c3782f28c3673c1a8fc8c8f42135477105a31c45a4e442914f68cc6e5a87f52cd999019460f51182984901,
0x18c85a8a1741c0218f02f37ede349e529c1574c070164256107589e65a01d5083102c03030022e89c0488e0000801c163601544472044a3760117301b2b4412842a008ab220086d4c02343c6e48b21cc12fc7b70c122e5107a86a324a77910d190b97d10317a437f8477e1e84101e3f9e798c299758211c199947f5ac424e077,
0x13494d02c035d02250831055110488e0300274c07000d8010ac2801601c08c10db6f12f09ca9245e9044a312d557301b068b52842a008ab220086d4c02343c6e48b21cc12fc7b70c122e5107a86a324a77910d30941190b97d10317a433d1087f8477e1e894c844101e3f9e71152a98c299758296d0a11c195850b9946e4b90c,
0x1b81d91a54f050dc0020d8661692dd71f6df6a52d12d55154aa21cc16cc9a0000400caf0441b2e1f07ad627aa5d6093191847064cd91665031c79110616c552a8d4068101c9ce2896b02c0a0040d00000011d26c89a05806025d9c70589a0165bc399b8238d81f4445e8f02f37c1176472044a370c12324a77d13e7301b191a4,
0x17b1693a105198a078924048758141842c069a0169b80a5d0048288550c4a53512474c655c604b462586474e4245ac0b5bc0502801034000000474803280160180937ae27a4904bc4b555bd36c1a2d4272a4880201128db5301c3049b922cc9224bf1a62639e1c2ec6e261231112d1880d00000011d200c092ecc38c5cd21815,
0x182417b84db09ca9044a3001bd735c23e8127083d3248973c1a898f7354250e8c98c849056e021cc12e4c885a4b7301b348b88c05c30940880ae2e867860324d8274988047809831835a435564ad5440d4487d98c2994c8492c30514c711c191152a10c8d8fc8c9940c96e4a9446110556418483f2493c8ac91d13801457da48,
0x105ee182116374932ac6b2b4415ac0b028010340074c0729c1500004280117580901a637fc0336089b9c4c6e90230515760118797a860323784a8f01c47809508045440d5d40a92c139bc209a4069940c4281841848810be800dd04d4e7d4af3ec569604e1e0384951457c555ac0b5bc050280103400000040440901a637fcac,
0x1024bb058d437e199a24d1a8642e412249eb37a01120f11d9070324e3ce64064420c0460a417695e6198ec0ee4a035500251f19d5517d6b02d6f0140a0040d000000240698dff2e9ec1902f2f4130e9eb37a05060f11d90b01a4e1466804c780e0005516e02c0698e4b79c176945b3501a41c0c738a299019760111182937ae2,
0x192c308fc8c10cf3105a393c76915433c0de39a4c378857a86a781c582ca0190b919d450489228c3673c1a804483545b41c0c990191182952d42474c65545f5ac0b5bc0502801034002e9ec000040240698dff059ed530d90b0c14563669e1e5ea3469a3c0713a561420116d55d7502a676126f059254513d0ac0a0040d00000,
0x13c4765545f938513784a508045d40a9bc209940c5ac0b41848800dd7d4af3ec5657c559604e1e038059ed988357f8b001cd6410a1028015a027034004dcb823cb70000434809300d8bacc5044736d0082244100919148902b011764a229c1574c073643f42c069a24d6cc9a2e4c885a4b8603283183478094487d5440d514c7,
0x14561e5e9254513d0ae3c071420117502a6f082650316b02d0612200375f52bcfb1595f15658138780e0167b6620d5fe2c007359042840a0056809c0d001372e000010d202619bb2ea0a6e973ae8046e728ee6008b614d3c2200875ee56d4c0376e43514c29c1574c077364e286e32e9ec2d59939d4352d42911596e48b2fcca,
0x1055d301e092f8d90fe050610b01a6804e4a035500251f0ca19bb0de129420117502a6f0826503106122003741340c970dc8d0f1b922df52bcc96a0bf328fb158f11da5813a4e144780e0167b4ba7b1fe2c104286620d4073596809c0a0056f0156b02d5f1555517d372e00d001cd93800010d2025a90b81407e370b0d8bacc1,
0x198c1756820058169b8234459682e289a4588b2ee9946e5bc390f2158c8498d81f5d02202c038f02f5083103002000088c406378147b8dd804487d4af41d233ed6c5ac4257cda4e1644b24f8c85a898e71c0211b89802c0303002000088c4068f5ff055ef2c403104aa24cac045d7489d91c82b3948802011bb5b5300dc458a7,
0x174c0729c1500004348d801c16bc01e98e50914f652cd99946e460f5414b08c85a849017fdef1c0211b898051ee8f02f37c112b452008b614d3c220087657d6d4d36c4f123cb76ec4c2dd7e305aa5a01d5083102c038c06d4d86c03002025a974c0729c1500004348d82ec06bbc191182905d5a0026491263941591e03800244,
0x10e016bc2620790535006bbd125fd68075740880b00e301b5361b00c008096a5d301ca705400010d2360bbbd5f0068b5008ab21cc12e55247497538bf920cb1c9ab8f92c3855176d8078de02d8f16c17d040725112b02c030300274c0729c1500004020d801c17224af82dd9bc5011b89800231848154c1e50514d03002025a9,
0x1874c30542e48c468dc395507a5b858938519a0131e0389283e9881e3b4d2414d40589c540455a01d02c03860794787803002000d2020ba01df11d01b3104d22003104ac045d9bc60a15cde1791008cae5526f0820d4c6651b83794632124154c088021b53008d0f1b922cbf362133d52311919365541e94a3da4e1464456878,
0x104d2230d0b166691621c2ed6f0e46e262360b814bc9501140b00e301b5361b2181e51e1e00c008077c400348082e817bcc6a190b9048927f8b04101e98c387acde1e451804483c52093c7a41d23554465ac42488c34e164870868c8490e04f5a01d02c038c06d4d86c86079478780300201df1000d2020ba05c14bc8860e04f,
0x1870868c8490e04f056f405ef301df186079478785a01d02c038c06d4d86c03002000d2020ba948640bcbd04c3a798663b03e92c307acde10cf33c52093c7a5544681418488c342c59870bb5bc391b8988d82e5404502c03860794787803002000088c4ba01816056f41902f2f4130e9eb379e6198f1480ec0f95511a050624b,
0x10790535205140060fd0b1656f21d3c252692a0d8bd4ba94a301b40b00d7408968075361b1644940c008096a400010d2bd83010cf39283e93c7a3b4635544679c3a488c30488e871df5404502c0303002000d202007810167c86a190b9048927f8b07acde804484101e3c52041d2398c29554465ac4211c19488c34e1649946e,
0x181ef89b8230c95b0b8640d5c1445ac7e8ed04c3a40126798632e8d225c3770c1297cdf3b03e326531d4a592c1334826540454a99e591255c2f75d0229a4a88145042c5902c035bc87030024f094000040200736417c06f600004348261ba3212664080154c26e08e133d5116b119365004994a3da5f37e4456875294167ca62,
0x10100801cd9615a00edf48919f0565431e2c37c117070076502166ff2562b2b452040c56b6fe0756814c536d0082cefd1411c078542242a45dce00843521cf8a50c6ec4c2801b90afc4bd0b305287343d1dafb5810a494a628c3673c1a2343c6cc9a9aafa969f3558ee354c22fc7b2e510436f91e88394150800fe7a8bd79117,
0x11300210cc14a08d0f0a006d25299b3268bf1edcd0f5563b8b9441ea1a8970ddc304a50235e44346447cc9688420c05ec0a082064a0fa0295d0e258de178ed18ca30d9cf0690895a6d4391008de70e8d568667610492f26f058ba2701223817c06051410b1656f21d3c252692a0d2099501156c95572255740880b00c0c00800,
0x14e077353052fc7b7a86a191a42e89c055110488e59a38501f5508315d02202c0303002365850000402007059f70a80210ca0c10adc0ca30d8df1bcd20988d0f0970dcc929df44f888020ba271b5301d301db922cbf1edea1a8646901223815444d9614000100801c1635305045d9408ad148103145314db40201e150890a9bb,
0x104ce082857440239bc209947f5ac42804c24e0773506f34826589e65a01d5d02202c030300274c0729c1536585059f700004020072ecdfc28a019d450020082c133823e54e3d3ba3f483072f306371f63782f8edc78f41f0fd978dc397a1e45b85818a3c9a0167f23b9b82340a3a444579852e82ca09947f19d455ac42804c2,
0x120e6e08d1117a3c0bcdfc28d209972255420c5740880b00c0c009d301ca7054d9614167dc000100801cbbc3472044a3760117301b2b4412842a008ab2200821cc16d4c02e55270c122343c6e48b47497324eb2fcd8538bf4b4da48c46920cb579215507a1cb099604e93851971e71e0383fde89881e7e708414470ccfe7fc92,
0x141d2a6796807572255420c5740880b00c0c008000100801df85bc315b813538007be097d25906dcd0f4a10a9c30488d0f0c93acbf3612d369231195e485541ea5813a4e144781966c2590f388ddc2c022da69160880216f0e5b534e3607c8f2ddbb13015519cf068c14a21f49cd51dd2529939109563b96a1fe50412640807a,
0x1308d48d0c929df496608205fe11d0e25904079ee4266d196630e0f4420791465361a4f1e87332e0a15cc667d5511a492fd1008e256812230d4f25e6fc383b7561c2191c418de0be235cc3813e163723d07d295c8150b95a5c6370e6549616e160745b66804e4a0f8ed34a181e4bbc34167dd0bc30d9614d20991e1e15011558,
0x12ec087657d6d4d374c07364948dc394f4874787850831030026ec4c305aa6c4f12dd7e2b45214c53078542242a0084328c3625c372801b348267343d70c1273c1a355ad2343c2fdf901df800004020c85bf0f48155118f0329223600b00c0c00800020062fdf948d6b1090616d381dc0b00c0c0080002006355ad2481338201,
0x17b4ac9bd503cd79944ee55ca6491278797a8f02f8607937c112ec087657d6d4d374c07814183643f42c599a4585bf0f2242a2b45214c5307854008432801b7343d25c3770c123482647878508315d02202c03030026ec4c305aa6c4f12dd7e73c1a28c36355ad2343c2fdf901df800004020c8c401f0542e8f02f8607937c11,
0x100004019d2059b814c0327011c550204072001d26e9d9974640bde1001e77b0123381605c139a40642818811879b80a5d0048288550c4a5bc059280d798663b03b02801540090340047c6700009018ba378cd1d4130e80079e0b811875b15f368fa6a12c3acc8c40077e00b00c0c008000100803969198a0048758299644023,
0x101ca70564a035e6198ec0ec0a005500240d0011f19cde334080380001226018d82e816c58e71b898050498c05c4d8275a43598e509940c4185b8cc254e4245ac0b02801034000000989806910d56b80c4185b9913235036978cc288535909d078544cf132801b33f12734ff7271116cd515e14348265ac0b02801034000200e,
0x134826464e953cf85545f5bc0502801034000200e74c0729c150000489806960d82ea5f150a006c1f14dcd1f8a30d9cf068d56b811c549dc504d6f0208400283c52240ac045d997645970417764196ce27eddc7e8605ec123388f2ddbb131b922ded2b0c154cbf328f3184f11da502364e3cc420c0d2099479695517d57181d3,
0x1464e948c44034000200e000048c5d786411c5cc90ecf70553084d662d194880ae6b93d49880168ff0407e564ad7301b94d86284541cccb07c5300919924f9148903a9332b01179117764a20b8648c05c28c3673c1a04c3a4d827355ae814185a4359165e42c0698da51e44e9a01305b16378cd798663b03b9280d5400947c67,
0x10608f2ddbb132041d4c154c13380f31860112250411070307a20e640826e02974010dc4ee301720a21543129401013609cdf1bd73279690d4d56ba6d196630e24597879138d2099571816b02d6f0140a0040d00008039d301ca7054ba97c000122601a5836017c684f0e486055308746984d662f88b2d1946e0d56b93d168fc,
0x10200e21cc10000489806298162e1d800c89c6c0d92c305400910cef47c32924f9867183a98885cc8474c653cf802801034000000901816884b96bdcd1a54f050dc0022186616c60ab00c6b220086d4c521cc16cc9a00004298bb040ab2e26d4882b39411c5e180c91e025d624d51034ab1ac022da4b04c8802269019b534d0a,
0x102801034000200e0000489806960d8984c504473001d26c9b57f3190a5bd71a45045f0332462b8b44c1ea73c1a4487d58deb355ae514c7975829165c8fc8c11c19105569940c91d13418483a105800e078924048758141842c069a0169b80a5d0048288550c4a26e6037c1112d552b441068b5535125ac0b5bc050280103400,
0x18dc2c36261964563e9a857c554f42b5bc050280189c894b462034000200e0000432406c80ea1bce78e8820501f500408f01c5cc9e508049b50e5d40a124bc9bc1602801034000000989a369a0165726026b1c12d557631b068b5008ab220086d5fc21cc16cc9a2e5af880ae49880564ad94c841152905f1a2ea5f29c1574c07,
0x10140a006272252d18a370b13d0ac0d00000024c901cd905f1e158fa3a258139f49660820478195ee4250e38e6c278f4661721015820141209272ba3b722213263d07c3b3dd5f1540a006272252d1880d00000024c901e3605c14c741f8f1c80542e8e8828603250040478095cc9e5440d9b46592c131e44e0595c9a4064283f,
0x1051342ba21325262003b3dd592b4150ba53212180c8454a51e02659159510ecfa3a0ed18df4539e70e8122f95f156051410b0180a0056f01668572272252d18a370b13d0ac0d00017c7800024c901cd98271f0e8122fa05142082050b0190e38de618e6804d72100ec0ee4a03541209500263b3a91f0c86f39e190b814c756f,
0x111c1905c209940c4191e80189828577f847440d19b80a410a1988355d0045a02750c1c4dc5c8f4218c4981c45a1bce75ac0b028018cc254e4240340000009898073541598c9204ce0001ff82e00624ea1bce7051348e882500405cce343c818271f8dc2c4f42b0280189c894b4620340000009324073666271c3f65c008da3b,
0x10140a0040d000000240605a00379fe4a4442101762a59158fa3a1f47f5ee425fe11cf4662522b504286620d5582016809d272b93717221326311243b3dc1598e33094d41bcd9988de290ba22806c8227224d20992d1895f155390900a0040d0000803800010c91744e1e03800263960176296f0c56e04d03001ff7bdf47f429,
0x16d08c76721524700841407e3c071420117502a6f05a690190a0fe370b0d801e154d9d2288b63c5d8045b0760de7f8ad1485314c1e1500210ca006dcd0f4a30d9cf06a01120d516cd20991b4d53d0ad6f0140a0040d00008039c3048970dcc91740001006058c741b220190a0626805a041d66e02813381740120a215431296f,
0x10140a0040d00008038000100605a256ca2d8c4df8cb232b0f3185ec338130ea50235e6198420c0ec0ee4a035500251f19d571800a0040d000000240605a042e98b0a80266888020ba19d1e025510364b0c04323651184f254ca006cc0131cd28dba974101c8d2099571800a0040d00008039c3048c91740001006059d22988a,
0x11762c2c932275653325f4ca301713609d690d6630a447066650300a0056b02c0d0000803906c88000100605a2531db237e691040266888020ba62cac045d9c86050610b01a6805a6e029740108d0f1b57f08b87943070bf1a4a7055d301cbd9963d0861c2ecd90b21a78c711686e262363b06c87c1412521991231113d0ad6f,
0x1c91592b65777a53210454a54d4496f015c3048077fcc9176591580a0055f1540d0000803800010fb05a004c437998153b2370b0d801e0c60dd2289121f5d80454531cad14a3f2305314c415581e1524744c0210ce88a6154d8a006cb63c5cd0f5b0760a30d9cf068d509632c8cd20991b4d54d449390913d0adc3048970dcc9,
0x19a96f0140a0040d00000024067d4172eb294882b3941175800709d275d3736c272a4117c0ae2d1121f5bc4bd4531c917a63f2304b554415581a2d4022ae4744c88020e8415b57f1e2490a7055d301e05060d90fd0b01a6805a6e02974010ba3360a21543128df9a487305b3268b96bcc69a224c94c2502202b92a99d262015d,
0x1924f96f4db3a98809ca92e26d044736d008245c407568141c02246b53cf825c372eb297d32801dff29c152a8933713b500405cc9e9b4651e44e964560280157c55034000200e05a0075d3770c123245d74c07000043ecd800f2ac9c30c99f19b0130e8f79ae05062549610b019e6198745b66804cec0ee4a035500251f19d5b,
0x104e190ba69018144d10a0fe370b0d8cae3a209401017327a6d194791381680259158077fd5f1553d0ad6f0140a0040d00008038c917400010fb6ccb100f2a2a89375d3729c1574c0770c1225c373245d3713b500405cc9e9b4651e44e964560280157c55034000200e05a00000043ecd8cacad5608094d8649d401cccb30d2f,
0x12fc696cc9a354255c8405d00487947870862e4c88c8ba5048250c1c0e04f858dc0f1488ed348f41f8b0b20542e4c89d2e86786032594cc4780997cdf5440d1d4a592c139a4064283f3482652d4253512474c648c44495144e4245bc050280170c1225c373245d8dc2c4f42b034000200e000043641701b2f025510351f0ca4b,
0x111125451390900a0040d00008039c3048970dcc9174000123605cbb30e68cc1605107d385b044cb476d802bdd7828856a52d1f60d37c11154aa765020672d2b452040e420f2c14c536d0082d59978d051411c078542242a0084339d433a5132801b9115991a6e7343d1e0651e8836ec4c2343c28c3673c1a9b09e9b80a30515,
0x1440d19b80a5c8405d0045048250c1c8ed348f41f0280103400000098d81701e04052702a8549bc10391bc4bdb4020913d0890a80210ca006dcd0f5bb1308d0f0a30d9cf068c1454bf1a5b3268d50961e51e1c218b9322322e83813e163703c5222c2c8150b932276180c9653311e0265f37d51034752964b04cd20991d31923,
0x187946500408f01c5cce35080443c815d4d1824be4445704c3a82d87798633b03b5400947c328642e052708145042c069a33030938370d7378a42b91d2e88a01b2f34826464e948c44495144b4624e4245bc05028018dc2c4f42b034000200e00004364178072e9604e938519115904875941041e065828571e883990209b09e,
0x15cce3800fe43c81305447b0ce0c95b824be3cc6104c3a9408d41c0c79863108307e8ed991323b03b9280d40202978cc540095909d47c324ccb28642e8b4ec34826464e948c4455c604b4625ac0b8dc2c4f42b05e012e88a2b91d378a4370d702801034000200e000043640781015cc56a354251b8ea8c85a305158e8821c021,
0x10f2322e8c1454bf1a5b32683c5221e51e1c218b93222c2c83813e1637132276180c9658091e025013b5510edfb724ed18c61cc8121d5e761e0a15d1034574011430723d07c15cc4d20991d319231112545139091c3048970dcc9176370b13d0acba228c24e00a0040d0000803800010d901e04cccea8e8821bd6a500403551e,
0x100004364cf094d45aa32168c14546e630700861e5181407e3c071420117502a6f05a26572690190a14204cccdc35cde290ae474ba228d2099193a523111254512d189390916f0140a006370b13d0ac0d000080381780400010d901f342a8549bc10391bc4bdb4020913d0890a80210ca006dcd0f4a30d9cf068d5095bb1308d,
0x16cc9a5400989339354252dd36870bb2e4c847c321b2398c85a851491b98c85981865a78e3381c0210501f8d1a64fb373784a8f01c4e9585c736508045b5579af355d40a99d84124bc9bc168995c9a4064283f01f3405e018dc2c3482646d35474c654e7148c4455c604e4244f42b5bc0502801034000200e70c1225c373245d,
0x11083005c133b03b9280d54009378cd47c6746d3553cf855c6002801034000200e364cf0000401a68054bacfde418b3e048ce798662ec086d4c50457c760112b4527b4ac7a73d7cb3c14c533cc613be723e33b078542242a008439408d9333a572672801b108304ae687343d2343c3b03b9280d31e6928c3673c1a6c4f12fc69,
0x102801034000200e70c123245d74c0729c15364cf0000401a680567409632168d41bc70084de12a3c070d2099390900d00008038d933c00010152ed439cd605107d385b044cb42bcf22dd3676d788514917d0d1c021048ce359b18f01c7b4ac795332e5884e958508043cc613acf95b5575d40a9408d920ef99d849bc1679866,
0x1058163482648c4455c605ac0b02801034000200e70c123245d74c0729c15364cf056740000401a682ee6fd0740962611e45189d8c93c761bcbb3c0ca874692f83c2302a008b62801b220087343d6d4d373c1a23cb76ec4c3545b3055341c0c3cc619902094150058169b80a5d00450e732eb3f3482648c445545f55c605ac0b,
0x125c373245d74c07364cf0000401a68640a51d0df0592e978cc9818f5909d5998e4ccb24d58d8b5488bdb29940c0f4ba4185b8cc254e4245ac0b02801034000000901a68050d59d43c2302a2fc69008b62801b87086220087343d0e04f6d4d373c1a8603223cb76ec4c3545b478093055341c0c5440d3cc619902092c1394150,
0x1010a006e0a21543129cd0f4df1bca30d9cf068d20996191d6b02c970dca7055d74ddc3048c9175d301cd933df52bcfb6ce050610b0180a0056f0140d0000803a6864000010062ecd49d80a9bf415d0042e8cd50c4a37c112b45214c5307854008432801b764a27343d28c3673c1a35675056743482602801034000200e70c12,
0x129c1525c372a89375d3770c123245d74c07364cf37116825b47d4af3edb38141842c06028015bc05034000200e9a19000004018142ef42538122f8007d204825b42ba216bd26200b89b5592b4111ce53211b4020454a817080891ae5b92a65030aa24cfc92506120dc459f69220038209538668666e0280210c121d5e249174,
0x1348265545f4e424008b129c1525c372a89375d3770c123245d74c07364cf37116825b47d4af3edb38141842c06028015bc05034000200e9a19000004018149dc511e0380592e9818f5998e9883593c764d58d5a0273c0ca8bdb24dc5c2f88b9940c0f4ba8c4496e0c04185b8cc256d008352765545f4e4245ac0b2246b008b1,
0x13a93394461791173c8ac0b8647b0ce04c3a798663b03b540090598b378cd47c6746d35474c653cf855c60364cf8141842c06028015bc05034000200e9a1900527700004018bad0c5314890078542b0112801b764a27343d28c3673c1a354258c8498c05c4d8275a43598da5798669280d3b03b540090598b378cd47c672ef42,
0x1020d49d9439ccbad0c149dc891ac022c4aa24cdc45a096d2050610b01a68641f52bd219916b02d6f0140a0040d00008038970dcfb6cca7055d74ddc3048c9175d301cd933c0001006d18f22e4c82dd368598185149359b18d1a62b8b41c0214e9584487d8f01c5b557514c75080499e038fdab5d40a1cccb9bc83924f91ed04,
0x1708fa73028348d66f099309380100f0000702c153620436c272a5bc4bc111cc91711b40201d5a0891ac50700022c4aa24cc24e0dc35cba22806d19d74dca7055d301cd933c970ddc3048c91740a0040d00008038000100f6362fd15346386d78d6763e1b996614b8bcd1017081b678a650326e028243ec111cd0616d74011b4,
0x13f90f204c15103256dec33a092f8130e8d2358ba228ae474de290dc35d193a5231112d189fa3b50080964275332ca2d3b1e618cec0ed500251f0ca190ba370b0080093d0ac0d00cd88100001c0b055063ca04d1c70258b13248900c6b89a6329c333506f4b4620200203403220142a891370d7748686d0172e88a7602d378a4,
0x12d5668f01c870bb84901508041b98c5d40a8995c9bc169a40642850813473cc619408d41c0c10830991329280d978cc540095909d47c324ccb28642e8b4ec8dc2c36204348d62e88a2b91d378a4370d7464e948c4455c604e4245ac0b4f42b5bc0502002034030100f0000702c16057483aa3a2086f5a940100d54797338e00,
0x12c4031aca70ccd90b23607e3c07142011753451115e0b625f4376014790703264065fe11c460a504286620d56809d3717231126330952d1895f155390916b02d3d0ac080080d00c88050aa244dc35dd21a1b405cba229d80b4de291c23e9cc0a0d2359bc264c24e015d200403c0001c0b058d5818258c85a351671c0212fc69,
0x10f4ba5bc058cc254e42405a06352058dc2c020024f42b034030000702cd90534a1c0963d0c9988a312cd81bcba228080080d00ca00d09043dc23e9bc264c24e1ce575cc0a0d2359d80b4de2900403c0001c0b35205d245d3f5b05f0101f800735d97395d2b55820253211272b8454a621326591583b3dcfa3a227224c81c096,
0x105dcc0a008009390915f1552d188c24e0dc35cde290ba228d23580d00c0403c0001c0b1c587814508285742c06440d1798639a0135d0043b03b9280d50c1c540098f42147c321c45a8642e0534a8dc2c4f42b5bc058cc25020024e4240340305a06352050000702cd9d2cdf978cc1d4a55909d9a4064ccb2428508b54881270,
0x19bc209947f5ac42804c24e0774787849976591255a01d501f55d022024000300102c710100f000073601405dcd35678424f4661ef7f558201f53a1272b8fb15a21325fe11e586283b3dd04286620d6272256809cc81c137170962c631124031ac15810a70ccd9d2c1681a33094d4815c23e9d21a1bc264aa245d80b488051b4,
0x10d0d59e1cc0a00403c0001cd80501734cdfd30b100c6b29c337486825c70220146d017708fa2a8912e8796f099371f68644f309778ed340e486884c98dc39874c30ecf75b85848c46324eb89e4f9a0a55507a4b4da1d0df9385157921979261e0389618a404ed9881e7ed5b414470ccfe7fd8904ce07602d828573785e44023,
0x14855f369f529d2c3ad6807572254090000c0040b1c40403c0001cd805dcd285e76d4893274d29cc81c1f47f4963d1c23e9fe11c9043dbc26504079ee424c2506630e0f4420791465361a4f1e87332d5511a492fd2230d4f25e1c2191c4183813e16370a312e181e5ce574bb1bdd80b51e1e15841d68074090000c0040b1c4a0,
0x142cec0f96042a4b04e5a7ce691607a20d6f0e66e08e3607d1117a3c0bcdfd30d59e0a00d1cc0a150115265d972255420c574088090000c0040b1c40403c0001cd80501734f4e2ac031aca70cdd2394873c02a489b23141126cbf1ecb9441ea2f5e445c2e190aa245d65ac1340cdc389fe11d0e2590407a6d196636287913a59,
0x18c8499881e2ea528c06d414d434f4e4497f5112b4d86c5a01d5d022024000300102c710100f000073601405f4f730243ec006d5b80408f2c4031acaa244dc3890e25a6d194791464f1e95511922360a70ccbe26dd21cc101f9cf12ca23d0971c0c9d35c23e89043dbc264c25de213243b7d088051b405e29431e618cba3492f,
0x10100f0000736014644cb1c9ab924bf8f92c53c97385514715276d802e0f078de06c8aa2d9d21512d6c17c0408f6e44d230c406874218ab13488211ba00c41148901f19c6a10029c332b95474868835312b09f7602d2fcd80de51828573785e48c4684cf5440235507a464d99bc2093851528f69946e1e0389115a220146d017,
0x14fc1b310030a9ce1f8a00d1cc0a17408816444090000c0040b1c414645b405c880500403c0001cd8040bb230d3d40589a0165bc399b8238d81f4445e8f02f37c2d7646874c33298881307406cc400c2a2344d6e08f0449b2fc7b7a86a220146d017191a428034730282e89c0488e3494d05f4f508315d022024000300102c71,
0x1488d82f84d6e08f6e8e423350220146d0175a01d5c8955d02205911024000300102c710519134a790100f00007360102ef523654a3d9183d64456a124c26207a301b505351361b16807416444090000c0040b1c4146440001cd834a790826e08e651fd111796b108df0b5381ddd91a0d412dd30cca2468a62201e46c4c1d051,
0x10c574088090000c0040b1c40403c0001cd8578589a0135bc399283e8d82e3b4d286079478785404505911024000300102c710519100007360bad44c2801893506f828573785e440239bc831ed04944ee55ca649128301be238b600c6b29c33748e50a9222a8917596b370e27f847438964101e9b46598c381e45193c7a55446,
0x13b03e540450300192c139a4a802c713615e0100f000072ec170567a1ba640823216a6e08c700851117a3c0bcdf1bcd530a00375f529cc81c0962c4031acaa244dc389fe11d0e2590407a6d196630e0791464f1e95511922360a70cdc228cbe26dd21cc10d4888051b405cbad44a00d1cc0a0d29e41644414645680757225542,
0x12b954371f6835d98ecea3486d1a54f1bd018c53037a544497f4d86c501f52fc7b7a8bd0b864354c2800fe0c95b7e8ed401265912597cdf1d4a584cf52d618464d9528f6911591e0659b0965c89543c81824be85d0647497538bf920cb1ca0399a565b2554265780f540d75304c3a82d878145042c595bc874f0940240079863,
0x10d1cc0a2213262bd58d21b43b7d03d2ea31124159ea294312f42d6042a5a7ce331b8bf1ecb94407a20e64081ea2f5e445e6e08c2e191116b0130e900499e618e5f37cec0f8c994c752964b04d50115265d930d5564495361b17408a692a2051410b1656f21d3c250090000c0040b1c4d8578880500403c0001c112ec17d6967,
0x1245ce57608204dc389d80b5b83550e258de1785a3fdc228e6d4391008ca00d1cc0a0d5684492f26f058d27c81223817d6888051722557408a692a2051410b1656f21d3c250090000c0040b1c4d85780403c0001c112ee7cd644b6ec1d904873c0030a9b22a88d13454911b8354971c09043dc6d605a3fdc228cc25dcccd5ca0,
0x13b4ced6c130e900499e618e5f37cec0f8159e8752964b04d5011564495361b17408a692a2051410b1656f21d3c250090000c0040b1c4d857888051b823c119f1b405cba9ec0403c0001c17d843e92c133b4d20589c5404502400030019a4a802c713615e000072ea7b1348c58cbf1ec0210dea1a8971c0a312c6447cc9688aa,
0x1438a00d1cc0a1c28d4d5684492f0d27c81223817d85d6d802ad7db823c119f088051b405cba9ee051410b1656f21dd2d793c252692a0d857809001722540c0040b1c40403c0001c1046c1f468514fc030a8a00d0d21b631124a312c8d136331b8d5309ce6f4bf1ee64082003f828d75ea2f66e08c3256dc8d702e191116b1fa,
0x11b9052c232169ff7bc70084147ba301b5361b1680740b00e3c0bd420c40c0080704000020de058d2d8c595bc874283f4f09402c030300201c10000083660746c1f468514fca312c030a9ce1f8a00d1cc0a00403c00224d40408c34e081348c58cbf1ec0210dea1a8971c06447cc9688aa24608204dc388a312d0e259ce1fa6d,
0x19b80a028015d0040340050c4a01c1000009378d29f55a914f69881e52cd9414b0460f57fdef84930051ee05b638c06d34f628f02f37d4c3660702c03508315a01d4d86c355ad305aa0300201c10000bb0207c1348c821b823c1126ca00d1cc0a1b405c88050d56b4bf7e4d981c0403c07040002ec0834f620a4470666207a65,
0x1282630a4121d44706605062650310b019061226805a007f9571816b02d6f0160a2166e0280a005740100d001431280704000024de87016d94bb1b8980021c8c4156d44d232086e08f0449b6d0172201473028280340100f000bb350d834cbed902911c1905c209940c41848801897f8b0410a1988355a0274dcb85ac0b82885,
0x15440d0e48692c13055b59a4068c05c428184d827810755a43504ce098c38804481e45141c0c93c76990203c0ca05b65874692fb6434a7d9b80a5d0048288550c4a48c445545f5ac0b5bc0502801034000207c01c10000bb350d837b6613c39218156d6180c91e025510364b0c0432365118630170f22b13609dec5a5690d466,
0x10100f01c10000bb350d86dd2d6a100154aa040c52b8b46ccf04487d2e5af514c7880ae8fc8c49880105a3564ad9154394c8439a4c11529781c5964561927e3e8af048927d0dd8044841c0c99019118296d01752d4257c555ac0b02801034000207c0100f01c10000bb98c877fc169fc511e03800263938176d832478098644f,
0x186032478095440d92c139a406028015bc05034000207c4283f361b773028280340100f01c10000bb3501734c11da4fd170e60408f6e44d2fcca3c476939b605a7f230c40687473c4b7f8b01348828919218ab410a19883500c41148905a02729c334dcb87486834c6f2b09f7602d37b666d017220145545f02801034000207c,
0x17655d1fa8173c4b13074067682884306cc400c2a2344d20dbf6e0d56b93d25c70168ff708a36ab676d01722014456802e4c8474c6858dc2fc6948c44870860e04f78d053a5135351291a6e1e8839b80a5d00450c1c8f41f2d59939d4352d4291159325a83ec5657c559604e1e0659b09e5c840504828ed340542e8dc2c4f42b,
0x10fcd86dc07040002ecd405f6b1348c821b823c11da5b405c88050bf1a5231121c2183813c150ba370b13d0ae180c91e025510364b04e690180a0056f0140d000081f10a0fcd86dc0403c07040002ecd405cd3da8f0219bb6c8aa12a0e1512d1f19c6a1002b9b0381605107d44d838353176d800de098288583e8337c2d2c282,
0x1351392856809d052c1372e00a0040d0000704000025fe34a0a1a8649f812249f437400801ea7ff6c2856809d052c1372e0d3da9ff375f52bcfb15a01122581390703078196640826c27a6e029721017401141209430723b4d23d07c150ba180c91e025510364b04d5f1556b02e370b13d0ae690180a0056f0140d000081f10a,
0x13c4763acf941c0c938f3920ef9913210830978cc9280d2fc692d5665909d54009870bb849014ccb247c321b98c8b4ec3713b8664d0501f500403784a8f01c5cc9e508049b50e5d40a8995c124bc9bc1605f6b9a4064283f8dc2c361b7464e95351253cf848c445545f5ac0b4f42b5bc0502801034000207c01c100100f000bb,
0x14c1ea8b0b25a43558deb4c89d98c2997582594cc11c1997d3222014474c64f42b8cc254e4249940c028015ac0b034000207c4185b3513973028280342b09f748686d0177602d0100f01c10000bb34cbe37c16a117817d0d04a2d78d053a51391956769b01008c381608f8c75107d44cb42bd6734a0a7ff6c7acde7953380448,
0x10117502a6f08016a10aa245d21a0dc458ac27dd80b60947cde214651aa0b381b405c880513d0ae3309539092650300a0056b02c0d000081f10616cd44e5cc0a0a00d00403c07040002ecd3801ea2f813dc0211c45a002328f415648ab21cf000c416c8c52e4c829c330449b8594f3642c1a36e8d8ec050498c05c8ab6d4d827,
0x1052758cc254e4249940c028015ac0b034000207c4185b3513901c10000bb9a1b8220a70cc4c1d1d21a01b310030a9d80b48d134de215b823e0b1d41126e05060d90fdb405c880500a0040d000081f1cc0a0a00d00403c07040002ecd32f81242a8564c514fc215848d13403105b823ca70cc1126cd90b23607c1564a3c07142,
0x112415dbd5517e3309539092650316b02d0616cd44e50b0180a0056f0140d000081f2686e007040002ecd380374172316d53609e1d1a5690d4bea12630a4de7f847064170826e02974011430723d649231123309539092650300a0056b02c0d000081f10616cd44e407040002ecd380015dbc1605c209b80a5d00450c1c8f592,
0x16da6f08076dc4164ba6063d6663a620d5356356809e2f6c9371703d2ea31125b405c88051539c55517e3309539092650316b02d0616cd44e4d90fd0b0180a0056f0140d000081f2686e1cc0a0a00d00403c07040002ecd305375dc1eb37812a14bf328f11da4e6d8164ba6063d6663a620d5356356809e2f6c9371703d2ea31,
0x197d3205c209b80a5d00450c1c8f592053758037428034730286d01722014456805351248c448cc254e4249940c5ac0b4185b351393643f42c06028015bc05034000207c9a1b80100f01c10000bb34f78668030a88b900a70cc8d135b6789d21a1b823c243edd80b41126cde128bddccbf32942010ef9c8f11d97502a4cdca4e,
0x14dcb834f78814183643f42c069a1b8028015bc0557c555545f034000207c220146d0170100f01c10000bb461002b8b46a5654487d08f77514c76ae828fc8c1fa81105561307491d1306cc400c2a3a1052344d789626e08f19b760449b04a852fc692c683871b583a308c05c1aa174d8278b0b25a4354c89d98c29594cc11c19,
0x19a4069408d920ef42818108308118b51e5a46d3553cf855c604f42b5bc05378cd9280d798663b03b5400947c67020020340301c102ed180000b05016de4fc7596b16cd50408f371166e44d825b42fcca7d4af3c4763ec56939b69618a230c405a7f06874218ab1348800c4129c3374868988352b09f7602d5a0277fa0a37a7d,
0x101a636966804c16de54f3e15517d2d189390916f015d80b4de3364a035e6198ec0ed500251f19c080080d00c0403c07040bb4600002c14a1936852662d8f20d9312b8b4831834487d514c78fc8c105dd9065b3642c389fb8d81f771fa359b18f01c1817b4e95850804048ce5b5575d40a7b4ac2e58899d849bc163cc613acf9,
0x13643f42c069a01346d35474c653cf855c605bc05378cd9280d798663b03b5400947c6702002034030528601c102ed180000b05f7a1c0c9224963d1c23ea263dc9043dbc2643a324c2502202b926201592b6536187332e493e4a312cea4cdce574d5095e445ca00d1cc0a2321242e190d22e230170130e93609e05061690d50b,
0x105f7a05286798663b03b9280d7602d54009378cd47c67020025bc054e4244b46256e6a55c605545f034030100f01c102ed180000b384f22e4c82dd368598185149359b18d1a62b8b41c0214e9584487d8f01c5b557514c75080499e038fdab5d40a1cccb9bc83924f91ed043a93394461791173c8ac0b8647b0ce04c3a81418,
0x1030b300112a340102ce10000c2cc70258f4708fa2410f6f0993094049880564ad28c4b94c84324897395d11570898e728034730289566b1b8ea3542534a0a3da6c8e8828c9927fcb97c37b500408f01c1946a1817b5cc9e50804048ce9b50e5d40a7b4ac7acde124bc9bc163cc613c4769a4069408d938f342818108308118b,
0x10b86404c3a8141842c595bc398d82e795333ad9b53c9747287030b302ce101c108615f0001579f7d8de35604b954a17418bb46009340000551ca1e07024d0000d9a317e01c10024d0000b7a2c79024d02ed1847b7c0021857c00030b30000934031030b300142a3e2e030b30013aa3845030b300150a2078030b30011edf17f,
0x102ce153e89000ebe0cbf02ce153e8900249e1927024d087b8100124e0897030b3473800014fa25470553a0e37f0021ee0506024d085b7e0011ce004f8615f0553a00038dfcdc8615f0553a00216df8ef1083005c139283e3b46679f7d924bf53c97472879a4585bc398d82e5428802ce101c102ed18030b38615f000154e917,
0x10024be28f22b954359da3782f835310de0983ddb455dc8d5a78f41f51a318dc39903875b8581d16d9a01302ce18615f030b30553a50a8f4ea8e44a8d024d03668c2de8b2e68a0024b05f890c0433be49e180092c16e20ac01c103cf85001ede317902ce155f84000f3e158801c103af83000b9a28a6030b34938200157e119b,
0x1e581f0553a8de900023de579302ce138b9200146e50395bb9100237a41fb01c1077390000e2e485902ce142b8f0016ee45fa04a0c1838e001dce401801c108138d0010ae3d7b79a0b04a0c00060e383a79a0b04a0c00204e34ce7b78c79a0b00012830662ed1801c103b38b001e682c3e02ce15428892f8a000ece2f8905b88,
0x14c4154e837e760ce7000e795444a8d024d02bf9b0020ce72090553a83f9a00037e74f237b993668c2de8b2e68a35b98000afe6ddb024d0457970020fe69da4ea8e024d08d796000d6e602f024d050a8f8f795000dee65dc030b351b9400115e5da78615f8de9000235]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat5 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨5, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨5, by omega⟩)) c5_K 10 c5_P (by decide +kernel)

def c6_Kw : List Nat := [
0x1000d30018b00000001d7460000000000000000005c800000000000000000001980000000000000000000000000000000000000000001f6000000014300000000000018365c000000000000001093408200000420000000041cb156c000000033d5e00000000000000000000000005cc00000000000051000001675715f00000,
0x1000000018e00000000000000000000000002ac00790000000000000000000000000126000a725000308001e4001dc00000000000063400000004dc0022000818bd000440008042891000000000074c00000000000063d7100000284000000024081000006f5660000045c00000005a98a000004640000000001990000000000,
0x1000aa0000000000610000000000000658000005a0703b708000ddf3000001d81a575f1000002144100000000000000000000000005d9957c80000000000780005905c55000000005352dbb00000000000000000000495366e800002070014c6c00037400000000018c00000001a200000000000011c001d8000000000000000,
0x14e8003c800001be001295343f100546d80000000000000000000000000000000009000001350b42e0020e3e00000000000000018928ca4000000011a0000000000001a00000000000000000000000000000df0000000000000005d000000000000000000000000019f000000000000000000000000000000000007e00000000,
0x100000500b00006b13c6300000000930008700000001d00000000000388001d000001fc000be3700043000000000016c000000000000122001d40000000000000000000000000000000017f00000000000000000000000004f0004e00000000000000000000000000e1000a649c0039c00361337014800000000005f80000000,
0x12d80000000000000000000000000003940000000001320000000000000000000000000000000000000000000005f400000000000000000000000000000000000004e400000007dd3d0000000000000000000000000000000007217c58000001cc00000001c0331b400000002a4220000000000000005e000000000000041800,
0x10000000000000005e4000000000000000000017a00000000000000000000794003bc0061800000006480000000000840008647c002f0003500013000000000000064400000003040048400851b90003a000c30e43500000000007440000000000000000000000588000000015815000003914a000002e8000000044c00001d6,
0x10000000000000003c00000000001ec6140000000000005a40000000000000005b0d02300000590000000015c3118400000001a02700000000000000058400000000000030000000007b93f000751884a00000000920016b0000000000001900016f289b8344000011e0020835c003480000187001700000000000001160010b,
0x15d40000000000005140000000280000004e0c83600000000250a8300000000000000000000000000438000000017400000001c55a000006c94f000002e4000000036800001a843c00000000019e0000000000000002c80000000001a700000000005dc0000000000000000000000000000019d5ec0000000000000000000000,
0x1358000000073800000b5695d5000000000066c0000000001b52d12f000000000069131000000000000000000000000000000000000017c668000000000000000000000000000000000000051800000003c4000000000000000000000000000000000005e04820000000a40000000140190ac00000001200c000000000000000,
0x173c00000000011019418170a8539b136d812e0d9000d500000670e0000b34b800698000016d0000000000001120000000000000007acc53b80000180000005a0090840d02c1358c0f0186000000000005b9603d4c42fc111241d000380401f0000000000001d20000000000444000000012c007f80006c3d0011d714e900000,
0x4030040a0bc05]

noncomputable def c6_K : List Nat := unpack 10 c6_Kw

def c6_P : List Nat := [
0x1580080011757c00844b3031921fc021f8531f4001f4ad21884034723ac282e03602818001e56cc055380721d644184a5781957400210861f4021f8400155c001b1214b614505018af001dd2c4e27706a018af3803538c9f02c312bc58001dd518055147c8255b0655a008ce000841f4531f559024024f46403017002375bc25,
0x1485670021b2f40c64c8242c4a360230016e815d30140b29d032044d23c1b2c003238001f4862988905507068cf129660007d2188900c8e0311f16951044bb16408000000140c02c881a5650848012d0600086294a6008e90c807590eb0a00a06000795b30154e21d0158c080011d5880085cb9030425840605000814d942882,
0x11348f00c6b220112b00f5400c5d00447c3350c29864838f4911aca11c4d3020000000b2980c8d886850156d8a0130d208109270b32b00f590b25d0044ccb150c298b50a8f4410f4d1020000000b2980c8da3200c144316a0fcd0002368f414104a00810913108000a6224ad00c6b240535a42120000298a22b4023756802000,
0x1298d528c0c61d7e18d7d048b67c97c3e17b571114ad7a895790ed7877d778a5762c975395743297320172261717f8b51397014890410b42a1102b00f5a0d45c10f5d0044dd0e4fd0d0848050c298c56f8e56e00d0c8f4410f4d10fcd05256d4bd6c020000000402ca6032368c807800146056b0cd0b002007fc122d88106cb0,
0x161c0002cd929804354a344c9219cd7048b67f8b5410b45a0d44dd0e8c5861bd858758478c6c2f9832d8843a42a23182210ce06881148901348f084808283800c6b440372b00f220115d0045400c50c2947c338f491864831c4d61aca105181804b9019128ccb88dc5c41cd5020004f45b5ad804e4b748d7f534050000402cd9,
0x14ccb1864838b5151aca1050418dc5c8f029020004f45b508040340928ca2355140000402cd9299ce5d1a263459630006b1c1045a062c2937000739cd0411a6281f6244d23c00298a2274022e913289880000402cd9299ce3551436c66248122da0a0e1fe2d6012e406449073556b36938365100dd042d00900974025683600c,
0x10340807d16544111487f2246b008dd2b00f5d1a228ca2355140000b36404299ce6a0831aca1002198d8150ada10a4dc045a07299f7019e3419d3199c4d19b4a91159d9a5759927d982559713d9622d956b5942f5932cd9286991841901b18f8e10d4f90f5c5102a58e084a0068cf130d2008ba22011270b35400c590b247c33,
0x14547135a190ac6b284146a637172332e13d16d392dc0d0080002cd9298d5288096a80f5d0042b4dd50c2900d0c8f441034020000b298a2026328d8146a5a80000402cd9299ce6b0850e4bb0542b85c422e0196c8931511b0411a73119718de349a7331a64d8d44c1a58dc5c5a5a458da386033020004f45b2851826d174780c,
0x10000b01e04034e23846038000811e704c6d2486736c122d8007fe0b801c66b8000100b364a66c9ad350a3739ac0000b010d9299ae6aca344c003640b010a6355ad1ac022e8ac03c9c2cc88045740256437d500200c000096a800364a602cd5289ab1ac022e8ac03c9c2cd7401088045642c9430a550031332c63d2451f0ce2d,
0x10a6346c5420113a6c1750dd6d471110e10938e0b21a032f4351cd1b17d392dc080000d388000100b01e048d8126cc744481c2bc5451431020000000402c0c6a07c290744481c2bc54514311f40d2b0536a4bc7645215493175af020000000402c0c37c84739b22181147c860d47304c6d828387985e440373b05d5d00954008,
0x1299b20000402d6e365c91b0e90a8b6210000100b01d4c78c85394bf839202c0770d8396a88783061088434481c6a0a451431454be020000000402c0c050101f1221f8032387c291a910c231d81147c871d5b306488045cf28c85211b1100b910950030d52e0b7182164791f0ce3235a1434c68476190ac7024414104de0923c,
0x146c5f020006a0a40000402ca6030861f01048d221f40d0451f214e5788d71989282838379b5440372b00f73ca321c756cc195d004354b82e44250c298c8d1858bb8f4410f10a0e0850542b8b0b1860334c8b24780c595b45445d404e43b45e7ed2179c6d184e1049b38dc5c020004f45b4e4b753405034e2814820185542c4a,
0x103cad019d9148880445d1e150031b11011f0ccb7182192161412c392ec360e41511217108b8065b224c542f01048e0c18512071a8291450c51b17c08000000100b2980c210861f1bb2405333821200031ac0029884224ad0191e1a1b80020d85815111b78d9b61acc08546083cbf2d8402c0776c0766a8870884305122454be,
0x10a14f048000100b74807030872b1be4985e6f400791db04c3b280206f04c420002988929403714d31c0910023d85015114bb0e08500216864140752515d240404c760536d03a378242e85a508044780c5d40f544112b40d224151f1bb74c2d29c2c020000000402cd803084219276e82b6e400749d90404c09142010df14d75,
0x114c7d1f0315101c44c61834440501d860334780c54411224062b1be85c422e0752192774c2d29c2c020000000402cd801c0c211293982e294130edda139e6178e0134ec1754407150031131851f0ce0d0e6190743712c1511615180b6101b01e05c14810131d814cde0923c0a5420117503d1b17c0800217109e51c8b81d4eb,
0x1834440501d85c422e12a2e85a8603378ce553405854600200046c5f2d884211290000402cd801c0c47dc024c542f01048da82907d054880e9b5118871d5b3065d30b4a70b0000100b3600c2ecb84a8c1090a604465001d26c9b51192515d24001d26d4111949219cd7001e282c131b9bf0b128001e276c12198800809000c7f,
0x12e12a2e9c1220115400c47dc08546078ce52d88421129020005340546c5f29c2c0000402cd801c0c70c723ac287903b218157684e1f0313804d5101c44c61834390dc4b054458f029508045d4374443882c6e53c12020000000b29807031e2850892e4137086e04866828387684e440373804d5d0045101c50c2944c618f445,
0x13608571c2853c0a3a86f470562e07521815220111f03102402540085101029c2c01ce70000402cd80352b3556b369062e538364d4288a23760071a0a0e003715fe2d5100dcac03ca4711042d08804409009740256c29d68361500200c70ca70b0000100b3600739c390dc4b05444830614481c5144d3844e76c6604dc285c42,
0x10e0e00d5100787d054ad01800029455d4a601c86211e2224eb1591d028b81d54e0600b01c09008000100d21c7a730000100b01dcb361ca0000402dcc1c0090093d1900c05d6e724000100b365cb720000100b361ca1bceb0a0b81d48649c8571d4f0480d4ac0739c000100b361c82a0e90a8b62100739d4d0140d4ac000100b,
0x1024871e8000100d2980781012761cd5acda418b94e0d9024020000a03407804d54bc4f53c0a3a87247056024020000a03407794b93a8e900c6b290e82b01e424e34443880cbd82c860d47304c3b7684e380351f4152201f3b45e79c790000a515515b57529807810867912c3982e294131b400811e479c79198131b9da13a0a,
0x127410351d92f05524c006c9a90441346c5524c10469cc465c6378d2754cc4c504750fe4c0a14609b45c1f458a3289cf28cd54be0042c3274dfa391004b89d3484d280521fc20748023a4aa744a43a0ac0790f7410938d110e20973e032f60b218351cd624b56437d6836172739b3064b93a9e44b00b01d44041500216c29d74,
0x11d8d47642210c1104da8150ae1a8e00d49c4b87d055013908807dfb484ed17861385e71b412761b3064b93a9e44b0871ea05208061550b068a70f16f1913c1c009009740256c29d6437d624b550021440400b01c00010d90349475c29371c6378cc4c4fe4c09b7584b41c1a33c022e8a3289cf28c0b01c00011632980721889,
0x105c0d25000010d9040897681e5d0044443850c2982c688f48878c6c8546046c5f020003a447534050000a0323601e042b0b74cc1f5400c3b47147c5a2ec3a020000185542c1a02c075bc170349400004365b4221db218351cc131b800811e282c6810415114008da148f48802c843ad4d039e34c91a19c6736cb6102014bdb0,
0x12b0950ac14076180cd1e0315107ced179e71e5e51ca17108b8065b230424299b476c89768eb13d4f04a37170080013d16c06156052090b0680b01d6f05c0d25000010d9040ec0d544070e11a9131d0af151a910c231d9b1100b74ccad0187d0548502d4d014870614f04a37170080013d16ca70f006156052090b0680b01d6f,
0x10d4af1507d034ac255d91485d2a944071bb2a5a904d1318574010c13bdb30660d0e5430a61e3b8b9108374823d1043821616074150ad253b48502d4d014870614f04a371713d16c061550b06a0f2fd152f808000b01ddaa4d8564d5d24d0a70f00b01d6f05c0d250103b000010d9865dd308df14d100780b01c00010075d5d8,
0x12a9bb2a5a904ce1139110e0c14e1b3065db4a20b219ec4dcb91c82d3c4351cc2e295e41e4131b4080008502d4d01487060eb13d4f048f33c15731006156052090b069dd770e327d4730cb01ddaa4d8564d5d24d0a70f00b01d6f05c0d250103b000010d979dde071131d1450d4af1500b01c08000000100c381a81f0c51a8e0,
0x11f41529c2c3643d020002140b5340521c1802c0753c120000401c0c04575851e23808977c0450c245d49537c5376452174786c4402dd332b4062201f3b45e79dde5400c47c33865dd040ec814820185542c1a29c3c8dc5c2140b020005bc174f45b534050349402c07000043643d09142010df14d75078ad0347c315d91485d,
0x10d40b01c00010073a811789451f1e11691e030bb0e95107c8977ced178e1139e7295db1982f4dc131b9ed4e1e31b215180c02a4b6101ba2a9b01e05c14a0a0e1d8255100791b17c08000e911d4d014f33c00b01d57311b5195d30b4d90f40001007030112b175780390dc4b0544485c422e019830616c8134481c6a0c5514eb,
0x11c4bb0e8ec07c890547c78550031440711f0cd13186192160d0e4393b83712c151161f3bde31b215180c02a4b6101ba2a9b01e05c149d814cde0923c0a54201175780a70b11b17d253b408000e911d4d01487060eb13c0b01d4f049b5195d30b4d90f40001007030112b1e2064b91c9b204de40eda815012198ae1a9da138e0,
0x16ac7750c292c4bf8f491838c01c5e41a88387cef0501d300a985c426e9e32e019090a66c8466d03a2e85a86033454be494ed020002140b5340521c1802c0753c127644c74c2d3643d044f20000401c0c2211f7981f5400c3b47147c5a2ec3a224062b1e26d46574c2d29c2c3643d020002140b02c07534050000401c0c044f2,
0x138012225e51c8b8065b2119b40e9e6178ba1c4ec07d500311f7987d03489018ac794113c8eb13c870608502ce327d4f0494d0154730c0b01dd30b4a70b0d90f400010070313a0114309175254df14c08001d9131d30b4d90f4113c80001007030ac794a50bce6001e7790122246a2bc54380c51f40d6a4432b09508c875d004,
0x11e8090097402550021440400c4e80b01dd30b4a70b0d90f400010071ec6746c0e2d8845300b02c070240200004034853cc3b04889794ea2e0196c8466d03a7684e7985e2e871380353b01f1f40d2240602c0774c2d29c2c3643d510105400821c7a0313a0000401cad211e721c2210dab1dda8314b1414e1139dc4e5db0ec60,
0x10780b01d74024000100d2b0e87a44f53c0a3a86f4705602c0701c7b0240200004034b931878170520404c001d26c1d91f02b050418dc255b81a4281481068828348f02f02c0701c7b5082e02402000040351178a19379e81c4bb0e8ec07c893ade31b0e911d4d0391a19cb6101b01e1b51945c14810131d8254ad79c853cc87,
0x17a5100780b01ca70b0071ed121211e081420b97402409008871e9b5119d30b4d90f5b3064b9318000100d2b13d218351cc0082e04048961d82210c1104da8150ae188e00d47d054880e9db198ba088131ba197a20a0d0df14dd91f1b1100b72a1e3084a70b0071ed440411e08009008871e9b5119d30b4d90f5b3064b931910,
0x11207d034871ea18088090091e080bb0e9b5119d30b5b3064b931889018a70b0d90f4853ccac4f4000100d859ec1d82210c1104da81507d054880e8ba08a19214393ba1f7ad257a9563c0f24f1ec4ec662481225a05050ae1250b06a0d0e56f0943712e36220151160a0d23c0bcdf14dd91f1b1100b719e150991b0394c11ce8,
0x104413388af6a054771392b862180e076c3b04889794323ac4f53c0a47030859ec79857380352ec3a3b01f1f40d224062b13d6d4466cc192e4c6214f321c7a02402540085101002c0774c2d29c2c3643d01c7b00004035404fcb01dce327daa21d473d02210c1104d144f9a81520e300ae1246a20e0d110140740b01c071ed12,
0x1090df14cad018887b9d91f20b1a1b110205050b72a1e30850b068e911c8502c080016f05d4d0140d500071eca70b1d30b4d90f40b01c000100107d50030ed15d1f168bb0e808001e71e5e50ca050510b0696f05db5119d30b4d90f5b3064b91bc071eceb13c0b01d4f0480d50000010887b9ed2c077454f46a8875189f08843,
0x105c080007c25c881a40a14004004000180c788b6219ef07974011110d1430920b1a0df0fa05051e3084ad0350b06887060e911c8502d4d0154f0496f05c080007c25c04004000180c028500ec12199e50c9e3085da188eb13ce911ce00d40b0c544071131d0af1614d0154f0480800004004000180c1f09707974011110d143,
0x176cab6cc36794322e46f3ac28219ef53c125bc170200022069028500100100006031e22d89913544070e1189131d0080000a140000180c768ae3d43b04866001e2791db2ac375d0044443450c240200002850000060320a378f60dd74011110d143090df0fdd91f20b1a1d308db114605050d9154841f90b12803238a60556f,
0x174c2304413364556cc3642c4a2180d298062b03e7603f5bc171f097220692142a53405028503a021788992dc980100100006031a92e0df5042a3a0a8211f053405028500100100006030b72603e2b406378f629c4a82c6e428140488981079798573b05d5400c47c5a2ec1b214516d4a66c076094c108843044136a0162b8f5,
0x1220692142a53405028503a021788992dc982e5f30100100006031a9518283a86f219f253c12028500100100006030b97cd3f2c1f138d446a8871f94308843130810441306d426cc3600c7f2180d2b00f5d00450c2437d4151cc3020002206914c7d1f0972142a53405028503a021788992dc980100100006031a9238b87d04c,
0x11f47c25c850a94d0140a140e8085e2264b7261da3d4af059a951804004000180c23df9128a60190a050ac03e04259740120a3d9430916f05c08000881a4850a94d0140a140e8085e2264b726004004000180c048de7e13b19932048968141442c4a298062b00f7b53c5d0043cd45828f650c24239f437d4155cc45bc1702000,
0x13c4e35102c51c7e50c130ec4c205e50c81b508eb0a0031fc860354730d4f048881a4531f47c25c850a94d0140a140e8085e2264b7261da3d4af059a95188f7e404004000180c2b5fa1485d2a810131d308cd91550b128a6018ac0f9d80fcde7e0130ede50c9bb7dceb0a0c17d8861f8f3514037d54f049573116f05c881a453,
0x104dfc1296f0950a052360ae041b414075e615e18088bb06db5119b30d8b915a170c11e08009008ec174860347c0c544041d308cd9268a6018ac03d7402488045500200c00c04004000180b21013471481916e1293c1c10a154090080c00c000180b29cd92680450c245d40f37c3e2b5fa02850020000100100006030032bddc,
0x104dfc74c233649a2180d29806478201f0315101022011540088f02f024025082e7654c2b00f82834440375d00903003010010000602cde210f852c2b529d03dc1104cd6525a805a037ecae1885f499db0edb30d9e50c8b91bceb0a14f0291c520e0135084716c29c860347c0c544040ac03d740240c00c04004000180b76084,
0x110c231d8006a5b0040c80e43712c15116150991b0394c0a8e8085e2199da18a0c12512120e0135440423c0bc09009420b80c00c843e0000180b378122b9ff29825304006c9b50408a08cd91c0a67f53d1900900804004000340b74d6f8602853c0a3a86f470562e0366c8466d01b2e8228642b050418dc255b84a4281481096,
0x1128d9268a60548726db204c10321a8058ae7fd0a052042591e0807c0c54404088045500223c0bc09009420ba0a0d1100dd740240c00db1144b731c843e004004000180b37812800362e5fe010010000602db321c9b0a94d038e82a11a19c090080c00c000180b214b731c2853c0a3a86f4705602402030030000602c872e5fe,
0x115cbb06de71b5b519605051d308d0b128d9268a60548726db204c10321a8058ae1260d0e56f0943712c1511636222150991b0394c0a8e8085e21b812801b1144b731c843e20a0d23c0bd12121420b8090087c0c54404088044ec17550021100dd740240c00c04004000180b378ac08a190acbb06c14105b519637095d308d6e,
0x12b1b326c8632404004000180b74a020a0ea0c94f029e40ed1c521da188e0135440400c00caf059a904db326c8632410130853e5b01f1d80fcde2b004004000180b74813804512dcc70000602db1214f91f1b1145d308cb731cd926884034a60547c0c5440408804550020ac03d740240c00dd80fcde2b004004000180b218c9,
0x10aa1412ce8084360e5e219815111da18a0c1251212009008e01354404084018ac03d7402488045500200c00ca73e8000180b04a162ba0308cd9269d280804004000180b29cfa07415112170c11d0294e0a0ea0c9e4224138060c125e615e18088af058bb06da904db511810131121211e08009008ec175500200c00dd80fcde,
0x1220113804d448485101047820540085d0090240203003010010000602c270a14f028ea0c91c0c1e42261680c09008af059a9329e615cec174bb06db5229b326c86324113edd80fcde2b1b13e484018ac03d7402488045500200c00ca73e804004000180b04a041e05c14800765b0044fb04c10320006c9b06a4ca0391a0994c,
0x12140b156056a4135340e0408a46826220596d01b8504b2e8220d8398641d6cc36054442e45685c304740a53818478204e94d5d009024020300302c2701001000068348732c1d0544485c304740a538283a8327903b04a04860222ec1b6d48a044fb76862830492bc166a4ca6c4f92100629cfa6cc9b218c97603f378ac2b00f,
0x178c213a4472140b5340e46826220596d01b8504b2e8220d8398641d05444478205082e024020300302c270100100006836163f03482c684401e37c3e814142b40642c1a29c3c5d0090300302c270100100006224847896e8203482c684401e37c3e814142b40642c1a29c3c5bc258d8d00fa078d14e35cf778c21746063a447,
0x120c6b3001422e0f4f9153d215099468251b039dc3c54c11c2c51ce8084130ede22adda188e00d47d034ac0f9d80fd440411e0808732de50c8eb13c0b09d4f0291c0c2163f20c12409009121200c00c0400400018ae210df53c4b0d8390020d8501422c650404c74c23298062b03e7603f3782f8f441364708dc254f4645ba08,
0x137d4f5082e02c2783049024024484803003000062b884540897985704c6e3b01f2ec59828342248e4401e0087e2b40d1f0353846276cab51010540085d00921ccb794323ac4f02c2753c0a47030858fc8304902402448480300337d4f01001000062b88478a0a19410131d308cd91c13d1916e0f0a601888165b406cba08a19,
0x10300302c27010010000674ca7544811348f06cb000c6b2201f3b45779c798141442c1a29c3c5bc258d82b86022478205400821ccb794323ac4f53c0a47030858fc2b03e3782f5082e8f4450508b8304944848854260240246c0e030035300b02c272115001001000062b8ba82c450508b8542646c0e530473a02178a0a8f02f,
0x100c0b09c00019b1214cd1591d028b80d94e060090080c00c0b09c0400400019b321ccc3ec10320006a5d96c08d2041b2c04d23c031aca754488164ba82dd21f0ac0f9d80fcde0be3d115b11441422cb719e150991b0394c02c845408732e0c12512121420b8090080c00c0b09c0400400018ae230704f464360235b83c02402,
0x102c276a0161f0582b88c0100100006008a683821788683a447814145340e42c1a468265bc25850458d82b0501d860222ec1b6d48a85c30828348f02f044134740a4401e37c3e6cccc538182b4902187e14c7d478205082e5d009024020300302c276a0161f0582b88c0100100006008202120c19d1b038b61454c02c090080c,
0x12300400400018023f42f8f48837c3f854267648d46c0e6c4cd5300b5082e024020300302c276a0162b88c01001000068d885548bd0d47304c6d8141442c1a5bc2580949798578d888420e835e0d3b01f2ec598f02f294e92241537c3f21ccc854267648d6c8ca46c0e6c4cd5300b2120c08480540085b0a75082e0240203003,
0x1828348f02f8d82b4401e37c3e0501d2b47f8602214c7d2ec1b214cd6d48a85c306c0ca044134740a6cccc53818478205082e5d009024020300302c276a0161f0582b88c008fd010010000621d530ac1407618088bb06e170c1b51191d029b33314e060861f88554a37095d35456e0f0a68391e080090080c00c0b09c7c160ae,
0x1058ae2300b09c09009420b9500211e0800c00c040040001863104150ae370956e0690a0520483e0a0d23c0bd10078df0f9420b97402618088090091e081e615cbb164ec07d500200c00c0b09c89238023f47c160ae2308754c0400400018ac8406d04896001e782e0483c213a447788685340e814144682642c1a850455bc25,
0x15147c2b888854268dc2546c0e5b83c5300b298152100d220ad54008030000000a0223d2b4861f5541c4ec07cbb1640618c040040002951220ad0294e13d1c0c0ea0ca16075e41e415116050523c0bd0b068df0fe150996f095d92351b03a36549b13354c02c84034ac841e615e18088ec07cbb164892388754c023f47c161a8,
0x11200c84511308040040618c003780a8501c44c74514ae2bc581f40d2b01e5d00450c2421c182140b0200053c1253405444c20100101863000de0280c844062140b29c3c5340e5bc25468268d8418508b05444220ad5400885c304740a53818219541f0ae51010030000000a0223d2b60d8486a380352bc5801863010010000a,
0x10000618c0002c0c2e8ff0f804004de554002b09d0fc04004de554007609c09008001420100d025750dc0a851113080618c00379554746984e3453814074d73de18089d152cbb06c2b529b52281104db30d8b915a170c1a80591d028ae1254e061d95320d84886550ac07a3c0bc7c2b80900974025420b93a5351e0814404112,
0x12700002c0c21e160ac14076180cd1e03151174ed17a37171e71e4d808e0540d3d16d6f05c08001d2409e54054f04a17108b80d9b2401b406cba3fda8058ae3f80618c040040002c0c21ca78548a04413001b56a5b24004d5101c3846a44c7402000018630000b030ae3f8650404c7609c001b57490217550030ed1c51f16808,
0x12100d21e166c08d1f0586a0162b8fe749026d01b2e8ff22069020005bc174f45b5340546c5f01863010012b09d7609c0000b032171101422e0c1851207145134e1139db2ade31b215180b6144e90a884018a785617109e5404b80d91b17d4d0154f04808000881a5b0235b2401b406cba3fda8058ae3f80618cac27404005d8,
0x153c85864ab78c6c795013a42a53c0a5340e47056468672e0362d851218152100629d035be18749026c9006c08d6d01b6a0162e8712b86a7684e3b05d220113804d1f031810e20240254008510100321701863010012b09d7609c0000b278045d43750c29444388f4888dc5c82c6878c6c8546036023815032d8513a42a29815,
0x10f00b279d8270ac27487558040040029d570ac1407618088bb06db5119d308cd91c2370953d1916e0f0a601885865b30d8882b4b915a170c009009500211e0811d0280c0494e060040040b278ac2740021d561101422e0c124af059a9235b1144b719e150991b0394c02d12122170c0090091d0280c04804005d82700b27800,
0x147e1e0022016808874bb8700047e1e2b40b27889560005461f1640400489560002ee1c018a755cac2748586c002255802c0b2794d868002161b0000d410000221d0140d410005361a054882b47c2b95002144040a755c875580b278000350419d1b038b61454c02db01f084035d308c7c2b8d91c009009440413d1900c05d6e,
0x40c035045461f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat6 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨6, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨6, by omega⟩)) c6_K 10 c6_P (by decide +kernel)

def c7_Kw : List Nat := [
0x10000026e0b000000000000000000007a800000000000000000000000020900000001c100000000000000000000000007a400000006b400000006b000000000000056800000000000000000000bc2ed4b000003d000000002554d688000000037da85ac00000002b90a00000000006fc003cc0000000829ff000f21bc9600000,
0x100000001c000000000000000000000001ee784004c000000008440000000000000012d00044210002a40000000000003ec00400006f800000004b0005380000083000a8000e06bdae000000000000225000000000000000000006c000000005312a000000000000000160000000015c670016a6148800000000000000000000,
0x16e12e84c00000003f95e000000000000000000be114560000029c00000002ac6300000000002c4002bc00000005a46800000000006f5bc53c000000054552000aa2144e0000000030001b70000000000000000000038e0d6d8000000000000108004ac00000fc001b4000000000000139001b50000000000000007b40000000,
0x180c0055000001fd00082000970c432000000022400000000000000000000000001c4000000010c200000000000000000cc000000008419000ad21c8900000000000000000000000e8260e40000000000000000000000000000007b1eb00000000008380000000001c20000000000000000000000000001ef000007680000000,
0x1000003d4000001704c650000000046001c6968d10026a00000000002fc004d8000000000000274002700000133741c30000000000000e7000a2000000000000000608000000093c0000000000000000000000001f700116778005140042000570000000000000001355dca5528007d9784e0003f4003940031d810000094000,
0x10588c00000000000000000000000730e0c00000000000000000000060c0000000000009440000000000000024e0000000000000000000000000001802dc000000078c0000000799e52c000000002d0000000000000000000001503074000000a800000001905033c0000000995c70b0000000022c349480000000000003d800,
0x10021d002069200000000000000000000000000005e80062400000000018a000000000046c0098400000000000000076001905b00097000738009740027d7e00257000000000027a6c958000016d0025b00023040a10000000223228000000000000000000000002c00000000d42200000000000000003c000000009c260003c,
0x1000000018b00000000000000076c0000000000005ec93000000000000000001aa000470000086c00000007d18e0000000000761128a4000013b308c300000000009080043c0000000900d6001a48798f00000000c1001cd0016e001620000000000290003a4000021c001654fc001ec0000077000c4000000000000075000c5,
0x15c8001980048c0000000000003dc005f0000021900054001a61845d00000001b240a690000000000000000000058400000003ada10000041000000001f800000005103a001c55584800000000000000000000000e11fca000000000005540000000000000000079e4900000000007e8000000000000000000000000000000d7,
0x14f094000000000090c008200000000904d9001a387c2e00000000ee001fb000d00010c0000000000200002980000166002217c8000a400000cb9a1f10000000000000f00003b00207002200000092c000000000000000000024c61c005f400000000011400000000002c800468000000000000000db00119330000000059c00,
0x10000012c00000007cc39001c45641d000000000000000000006cd3d17c900000000000560000000000000000007a24a00000000007e000000000024d000000000000000000da000000011500000000000000077000590000000096092000000000000000001a90006d0000033800000007d58d8540000000765133340000000,
0x150c418ee3a2f400000002e81f58000001050a04a1f639508e600000002385042f0000055d49000007e400002370000036000002368d400774000006e58c000000000234501ab3bcc8868c685000124c98a244000002da0543a338c929001a51800800000001b140d18000000000000000000000d800000005d05b0000041800,
0x40d0180503a3c]

noncomputable def c7_K : List Nat := unpack 10 c7_Kw

def c7_P : List Nat := [
0x16b800298ad224034c129081ad00cdf000a62b45205cba06dac009ab00089238534b9aa47da9545a80200d0340c0000b3b03669c182544b2500337c53698001f4ad218845684050da55d5a40200d0340c0000b440784a11368d45688080340d0300002ce01386e065a1008de000841f453699a0024044f4b90301e002375bc5b,
0x1148172b03129c4223db76ed2d74c1f01430000d837cbb301d8515b60adb5001d974810264e21592c001d26d4111bc411702f040e1001d9725ce261b40a52a001ce724103852c15d2b001b56a811801b30a52a001ce734101a0e0405b24c82e0200d0340c0025f02d64744bc505b15cdb00200d0340c0000b439066bc4c2ec20,
0x128c2073c1822055014446d46f0413174db9000df2eccf360d46e89a07c57270e300856724e11481729c4228c2073c182b0310143076499000d837ccf351d2041310c1d96e00407c00360df2eccf351d36e432288567389800d301481772097220bd2b09629c700101f000d837cbb33cd4765d36e12f090430446f6d0552252e,
0x1114121c5fe05601038d44ccce1c8ba050de088d9028060840042906444ed4050582e054d8e54ddc45a5c30200d0340c0000b410794c865390121c400801e07fc597083326c00801ff0487170495701c16fc4f6f8596f4816f1ad6ec0031c1101002070b282dba000d837cbb33cd44cc5600d30148172b0317642f1744129c42,
0x1148172b031270e37642f725381744115ce229c4228c2073c1874c1f000d4360df33c11011c74ccce2fcba1cdfb399e7090612f8003b50101a04350d837c134e5c601c0b7893779c241984504823815360010a3a106444ed4050582dce714354d40082e04048232f8604d000811e704c2427066114121c40082dff8004b27066,
0x10fce8002368f414161cb000d4360df33c777281172400360df350cf72c9a07c570085628c327389814817270e7720972b0967603029c700101f74931000df360d433c10729c8000d4360df33c117249a07c57008561481729c70748e228c321593873898270e7720972b09676030011c7000d837cd433c117209a07c5700856,
0x12fc3326ccf1dc134e4003b50101a04800d4360df7413b3993a52c4802c0c0300d00008849195f8a17e8bf0cdcf33c7704d397fc59378a0364343542678433804258142101c0f82dce410473b0464009f8c476864758b4741bc9e1ac9d84cc239cc10011f4cd370210a418e84451883815640c01c5cd05058002368523d5c1cc,
0x1048238140a360773540e8004b7f815338727e837378228280f0010a419114150101dd24f87030014160008da328f5d40901208e054d9e602e0a03c064f5004f1041e564744ec0d9101e10b0d5071280a0156f0796b124009a66597c0c7589c1984504823828a037dd03643435426804258142100106429113b5010193d285fa,
0x10193d0010a44501418ed3ac0e350778009b3640a0c8a1810230010a4180782cdf7eccf049d31310027d0411e2d3123130c3d1e8004cd370210a8c90644414174a10cc9b04ca27e8bf33c77378a082ce93643435426804258142101dd2001064450a41501130e6184be002047ec132889c1984504823002048020b3a4e6184be,
0x10b9013ad65178ec0d9101e10b0d50712a5f7580a014080356f0796b1240d754009a665040eb3b0464009f864758b4741aca30505d4405c8f5d441d438cc3942cea4e4278dc5b4f4b95a8385b85a02c0c02404509424d9414c9404793f002699940d754773540e3640a8009c8102419845049d3338727e837378228280f7980b,
0x176145000df2ecc03601077d440b8a404dde0020b79dec785dd198450020b7b013779dc559db491da02c0c0300d000083ce2f4b88f7645205c882f4ac258a71c00407c0037cbb360c06edd3518c5531d8469d702c0c0300d000083a62e1d06b28c008b636055874f1640b80a015333800d010004000932410002699962138132,
0x103400020fd8c1440b8a404c24798732ed47378a082ce936434305e57b5e4804258142101cec0010a444f2418ed36c2304c248140a361e3305e27b1e12e8147980b378228280f0010a444f23b4073b147000df2ecc0361e31bdb4111d3518044b5ba7805c0bc1077dd85140037cbb300d851c430952f6d0446ed460101f74899,
0x15c9f50b8a4001e7790121ecee539f4471f302404030050000a3ae3d09d6a7c93850c090100c01400029078f0ed1edf10026f99017065f011c280026498c160a9ef241ee148176f5ed2b03109dec76499265eb715ea29c4228c2074c1f000d4360df328c30400460de9071e80085600091260a214def5216079d2e7980b0300c,
0x11862c1f9320ba3c18165179421025f0e97517c470a26f046651296b126331f408035391f00d0300002d079a0167ed3e1c0c0002328f415185fa124a5002689bc16045f94b5f802404579f703005000fb02a3e090121ec007920479c8552ca71c04c529d21bc882f5b411000014020441a360bb7f5f617d490487b001e77bde4,
0x16c8a8088a709043044f06d044000d82c0b82ec056a47d009ff299b220c86530542081a7f400360b82ec056a402044f03182c2041320000781e476c1a7f05f52400791db04c801e83c310151862c1fa3c181320b942101651797517e5f3be6f064751fc167ee651296b126331f408035391f00d0300002d079a0691e83c31015,
0x13c87c1344c2eda9208881545520db51bc1053c002ecaf011d21f9aa6c803548f2130bb0606e220551f04d6d4436a4a7094a808d4d000bb2bc041f9aa6c8030414f10c252a011801b3299ab538863cc7e3c84a3c4181b84c2ec1a2e8027fc7c2a5a8210882f5b411000360b02e0bb2bc0580495065fe12c941fd4e21ca66a94d,
0x1140ab2c4f52e429772027908018134000e23a80779cbb76caf3601380ca2048230020b7ee043e0ab2b86476c1a2e87379c852e4637944f2c4f47843336434814213804e3b0360000b428e6388ea018f72a02410c111bdb4154895281b5304d52c03548872a9b3189ab5447f540a7109d307c05804002c0b82ecd82bcab1b819,
0x13dceb334e381ce73324832e403da4419472818743bc78328160aa5e17a625625c55d640b96839562559331f937555315522d3123130e2b8143d1ea331f665129063ad00325478114b3214f31d391f16b124e0139101e0ec0d80a0140d01000024144295e2acb13d4b90a5dc54de41ec2c2041380c003a80779cbb76caf388d8,
0x1840006d5b8040f915c1e2685237c002b49d288038460f00a0e6ad511fd5025e0d6cc6228c2073c18000cf2ecaf31cd42e0b2320b001252830574add25481053c002bc041f9aa2edb200e0f385c838c1182c9d8284d8241d8201f1980033cc72c804738a22587e00a0e140d902a043e0ae059da048ba051e602dfa0de0a03c06,
0x12042e290003a0ea398f001cdf33de72ecd376caf35012854871455907c66000a2230a1009005687c134ac0c5a9209d90bc5520c5d1040037caf011ce6c886210113f8fb16cfa040f96e6126bcae23159208ad1408707c6600e1128c3273898280ac73086270e7720972b096760306d044000df33cbb34cd42f8b40155c10c25,
0x158a4e2c47833c16046690d56f07a6e17d74101431823d1626c4080a015722f1414063b5843f3a2375813d57c0d0110a578000241401e173cc4a3c41a2e8024007c13488155a929ca0221b53e4233fdcd1a0113f8852c1af19c8d3f5b9574872a9b3188a3081cf06005570b7338b50acbf2bcb90a5e23f1e0319ea56de41ec2c,
0x12a9b3188a3081cf06005570bf2bcb50acb7338b90a5ea41de0391e24dde4200643406611412854d503a0012e08224ae059da048d20edfe054ba051e602cce1c8de08a0a03d00324e0139101e0ec0d90e419041e5071a4e98514d84e465987a3b4eb3354f31e4832c72596664156c4113b40e35590e73314b32244194f158d55,
0x159c00735a96b8d25a8181b8505a402400a0221cd3447c135a9420835a1af19c8d3f5b3188a3081cf060002d0be2e0d42bcd3012163e85a3ec101a000739ae734d12085520c1059c006c9ae6a50829c233fc006b9a9041673cc4a3c41a2e87c1340240088155a929ca0221b53e4233fdcd1a0113f8852c1af19c8d3f5b957487,
0x15d0408ed618d56450c600fce88f45841c698dd609a4354295e52cc853cc7555624f55f5bc1e3804e41079028050340400009050b420c54208101a1cf0c8a2199b32981e21c86250512b44a25419424032c8832b9ae3487c2a5a8210a02b1cc21804858002f8b8350af2d0d31456a141690606e000a11f48200cb23ec5b3e810,
0x15596c411444a1315513b40d138762b8723586e0d5b0695ae1786a493351d8654f31c0a0140d010142d000024eb232181cccb002488fc17428513488b2b8647fc5976c1a80425354262e4637944f2fcb32d48a7843301e173c56339ccc3accd938b191065920cb1e0cf1c9659b10299905058115c8bc5b1049b85f505014ed03,
0x1299293503208224738982aa238004b72097810f876030372227f8152e814338727e837378228280f400c95bc1e440783b036439064107902805034042e4d300009015a90085028c078947b04c80768127980b79429018633804e3b03602805034043ac8c000092e4d388668296640a0488804687c1742a5c55e664163e87962,
0x10406873c323542641c699a43542a2601e256cca628866218940788712895144ad0650900cb25bc1e02805034042e4d373086280ac6a0841f0a900009014d32bc828a843094a8044f06d0442e87379c8536434814213b03602805034042e4d37944f3ac8c00009015a9009b20190a8989974c70044f03640a42c359a0694180e,
0x1024ae43c810b4c604d0c82089768127842b0188a3804e43906028050340439cd4000092d56f39064340007820904d0c296690404842e640a8178a6625626c40968395722f13755541406311da3b5b46f27a138a2453311989d4b3200a0140d010142d000024e7350cf1e465002449b4178a49b0c8a1002007ec1297c8315082,
0x1219a8210b55bcae43cd25b800024058b05e5902e97c3a4cc7e11c288b47405c191ac9d9b85f83d0e5d040388f750c6042c358f4619a0698cc7d9944a4182580059784337f88b01c3b4550d4e47c5ac495bc1e410790280503404050b43ac8c39cd4000093496e069e10cde513dda19007058e01380a0140d010eb230e735000,
0x18280f01a2b400c94550d4e47c5ac495bc1e3804e440783b036410790280503404050b43ac8c2b90f000093562d179640ba5f0e9331f8470a22d1d0170646b2766e17e0f43974100e23dd431810b0d63d186681a6331f6651290609915435391f16b1256f0780a0140d010142d0eb230e735000024d501a2b2b9ae348828a9cc,
0x1000e92dc0d024020000c0009512c940650900cb228088734d173c183562d1f04d6a50820d686bc6721caa6cc620162c3496e2b90f2d56f2e4d3000090082e5945e4cc7e97c3a8b47411c281ac9d05c1983d0e9b85f388505d0403640a50c6042c358f4619a0698cc7d9944a4180e810f88004b768127f8152e8147980b7e837,
0x10017401942030000014223a3a030000017245a39030000014099a38030000016806d4103000001360f63703000001642354003000001320f236030000015c9123503000001584423403000001266163303000001501ad3f030000011e1aa3203000001440b231030000011262e3002402000fd5e22f02402000f32422e02402,
0x17e837338724008f97c3a11c2838c52396463ee4541c033ac135724402c01561105102c030004786a024025088e5908d5a01b0000401c169916f94e435224245a410300002c0102402000e5918b551a404523f0300002c0102402000e314a3e02c01000fb9163d02c01000eb04e3c02c010010700c0c030000000b0063b03000,
0x1952522c4f52ce51326507715377a4f7d24e3540e0b0810c1158007104ca22e4298140a791723605031a4d7b8b62b816768123e24c3d1143802d95e4b94d138fc531164a1057196e492e8147980b91d12585483b046534c54ba4886475469118a2471aca3851701c0c0050588f05c4444c42cea8dc5b4f4b97f8154101c98c2a,
0x101e093c0af398d3350b804d75144bf2bcb50adea41de043064340125d0b90a5e45c8eb04c0001e093c1db2bdef398d3351e746c512d42b2fcaf780c67a95b0b0810b8a4000073c1db2bce634cd479cb80497401d111326f0450b5ce691696f94d0023e5f0e904070470a2630a9740180b0050700d642356806c000100705a64,
0x19286c860460505d3b4ec8cc394e4275a8388280f37822440079bc1182089439179b50b124a59a410992543f5783a4b741c03024024d83d5611002c015102c030005406b4786a4c83c3cc905c9165d0060000401c164291d5dc2f5d8135d4b90a4eb04c0001e093c0af398d3351e67951c144bf2bcb50adea41de04306434000,
0x1734d12dcce3640a7d9816bc67788fc810230c1152d42b0b18004c807801a7951c79d1b28c2073c183540e8004b3483b7f81539cc17b8b63097f2b81676812410474657e3d1143802d8c47684d7d94d138fc531bd1a1157c1057b3c57a87492954d9904d848c6d56cd751cb5550914a0d6450d593919889798389d109181a875,
0x1362681fe5461a403d874368852c24a1b0b7338ed02de23f1e71ec2c60013201e006816474d20edcf060a3080fd5e009009266150b021320f10700d740180b0040c001501ace92dc0001007414d476de4960b95b9734f0ea0300002c01024020010b0218407c57008de148172b0317642f174410418328088214b029c4232d82,
0x10080039c1d1b55495d225e80c0000b00409008003c43e6101f15c023785205cac0c5d90bc5d1041060ca0220cb609cd345f6605af19c30454b50adee2d8c25fce7304f4629195fa21626139583b62037954a71081561cd902a2c27e0408d01130de08a0a03d1001e2335a0f3563716e6f0652935d152d56e16a650415a36546,
0x196a0c63a176351d3b94e6324842a3e0b5740180b004f32410700d0b0200c0011e1a809009440b11262c0005ce00525d966095d4644c812478b90a5e4960ae059da049fe054d20ece7074f10f8eb04c0001007414d43865e5d9e75d02e5dcb90a4e7074f10f8eb04c0001cd3351db2bde50491e1214a4ed183040c0000b00409,
0x192cda1d47f9a410990199b8074440f0487182c4b8040e3525e7f815768122b816380dc0591d42c0838c523ac135406b02c015d00641c030000401d059856b1a16c0525d85d8d474ee5398c9210a8f82d8318e024020300002c015102c4498b00017380dc3b47b59a6e01e474491136d4d314ec1191a4461963e149703996c36,
0x1900f61d0da9286c8604641c0342c083a4b7024024d83d4c83c4786a5d00602c01030005406b000174621c3b11f23d010de5f3bdfb97c751fc13092690420502a64064d81426e01cba051e602d1136dda048ae058e03700b005642350b020e3148eb04d74018f32410700c0001c17800ed9b00a36050810242e8147980b3b06c,
0x1020e3148f10f80001817482620000401e6330c3d1e815186330e53909d6a0e2640666e01e3c1711136cec47e1d249231b519121542454a24e4e2c6441947832a620723011d0598416475360f56806d0b0210700cf324142239740180b0040c0000900800010079898f0e660055904400783cd59bc19454b599410518d89a07f,
0x15a8389a41041c0342c08024024d83d4c83c3a4b74786a5d00602c0103000000164620e9959124a1c47d231b519121542454a24e4e2c6441947832a62070ed1cd0522cbb2acd3144ae190e0370d90d0b5228b918cd5098bf2ccb13d1e721605085db069e513dff16601095e10cc090080c0000b0056806ce70750700ceb04d0b,
0x102009009360f5320f1740180b0040c0016806d440b0e7074eb04cf10f800019186485a5bc5b9a0118d9709b8078f05c4444c4008f97c3a4101c11c2898c2a995918551183cd546cc5454b553112518d8919719017b02c015d0065088e0240241c0342c085908d5a01b0300000016460414845d055908cc39440074e4279bc11,
0x12ccd5099e10cde513cb918cb5228d90d2050840798d740180b0056806d440b00c0010700ce92dcf10f8e7074eb04d0b02000010542786e1d814176330e51001d3909e6f0456a0e269042640aa620723011d0522cd3144ae190e00b63f14c4148613308b5228b918cd5098bf2cddb069e513dff16601095e10cc174810700d0b,
0x118cb5228090090700d0b021360f5320f00c001740180b005501ad6806d440b0e3148f10f8e7074eb04c0001809265d80c4113f8de2811001e6f04669042640aa62070ad5690522c7c134d3144ae190e00b63f14c4148a4524d4b1211864817481a9420852c1cf061ff165db068872a9b3189af19dd307e0b3a601094b7990bf,
0x11ad0700d0b021360f5320f0f324006025740180005a13996654686e1da1d24814175231b6330e51001d542453909e6f0464e4656a0e26904042462640aa4a1b2620723011ced1cd0522cbb2acd3144ae190e00b63f14c4148a4524d4b121ff165db069e7214d90d2050851864817480b13d201094bf2ccd5099e10cde513cb9,
0x13483b7f81597c3a4101c11c2898c2a996652b816768123802d8fc5310522914938493a52c4841c030180942c0838c523ac134786a0240202c015d0065088e5908d5a01b5102c39c1d0300000016465931b5542452224a4e4661c468424606e5f64a1b014174ed3b2330e51001d3909e6f0456a0e2690400c0000b0040900950,
0x101e3c17111131fa0dd0023e5f0e9040704799e13309da048ae058e00b63f14c414851964c060250b020e3148eb04c09009409991e1a80b00574019422390700d642356806d440b00005a629a80e3511e800717908504ca28140a360502e8147980b3b046864751aca3050588dc5b5b85a9a0119b8078f05c4444c7e8374008f,
0x109e6f044492960e6456a0e269042640aa629a87c2a5a8210ae059da048e00b63f14c41486133091964c04150e707406024f10f9584400b0050700c0c00009009360f50b021320f17245974019440b0000583f9a4354d41328a05028d814208224ba051e602d0e9a0ec11a3b5b6191d46f2786b28c141623716d6e16a680466e,
0x1024e0650002b8b804806024e06500076923370160fc00381940bc5d104101a1cf0c8a21981e21c512b4032c8832b8b50ade0069e5471e746dee2d8f44525344c455f1ae348d503a55364a02b1cc21a0012d5b35cd20edfe055283590411e225e6311d86a9ac6f279d80c20822414174de08a0a03d0e45e330e51001e6d42d39,
0x11b00b005501aced6540092a6d30c3d1ea3011c15185050ee330e4d34793909c13091e42156a0e20502a64064d5038d81426e01e3c172009b0ba051e602d1136d360f40900806024ae2e1da48c0c0000b0050b020160fd0700ce3148eb04d7401942238f3240003b5952a404150ae2e0001f28921004150ae2e0006a27c05806,
0x108806025104900037a7403c06025104900082a7901c0b0057401a6f9cc004412435809009299c80088e7f16d6e9c4008de7e064160fe659c0009be7335c0c0015a9bc004a6721680b0066865c005ba710426865c00996703640b006549b80056a6f1fc160fc74658009a197618160fc74658009526e368160fe4a9b4001d196,
0x18219b1310b021104910700d04494004067a0ec060250449400348dd0540602504494007fa7845c0b0057245a6d9d80043a770716806c0b006639d4004112533c160fc79660009b676328160fc796600098e7524a1c47d231b519121542454a24e4e2c64419409008ed654160fc0c0000b004001e5980c004150de9d0007628e,
0x179e842d806024f4a08007ba83628090092661621a04003d282624156683ba000088681622239fc15668000ee8061e379fa2c9f4000559a349a89f1cc664006ba88038060250700e009ec003552627d320f009009019e8008b27d2b004150d2374002819d21804150d2374007319912e0a9e5fe9e0008027b224060250e9dc00,
0x149c1ea2c0028a8c21ca06740349c51a280007a8b2b4836700349c001468a2c87ca24a0674836700000d272b9aea2004150b5a1c0020d9c0ac06024e7075e0a18002d687069da48de5a14007828647006024d2374f10f8ae2e0e7074d549a0866de7a10007968546c06024e7074f10f9da48cae2e20866cd5498d2375eea0c00,
0x42f7628e0419f1768d0028f105cf6781067c001768d1a1cc665cf678000419f0c8d549804150a2a300073d9e19803]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat7 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨7, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨7, by omega⟩)) c7_K 10 c7_P (by decide +kernel)

def c8_Kw : List Nat := [
0x1ab52e78d28000000000000269000000000000000a2e3366000000002f000000000000000000650008be34000000000052c000000088c0000000568007ee2e89000228cf000000000000000000b57e896a580000000000005d53875c00000007580000000000004fc000000000000001dc00000000000000000000761dd00000,
0x10000000000000000000000000000000000000000bac002cc0028c00000000000051d02000896ac009a800000007a00083000000000000000000000000000000000001e90006b38de6000000000065871000000000000000000002c000000001b0640000000000000004a400ab00032477001827aca5adeab0000077c0000000,
0x18b0001ed0c00000178b2000000000000000000971444a6140056c000000000000ac214000000000083400000009d000000000000000000000000000000000001d9ac800000000017bb7dea0010e000cd00000000002c4003140000000000005f1913fc00a888783de50000000000000ca00107001aa0000064800000003cc00,
0x10000000000002b40000000084070653980000116289b00000000000000000000007d36001ee0c8370000000000000000cd8d0019009cc761ce5148c832c000000000000000000007c2997f00000000006a400000000000000000001933c800000009140000000000000000000000000009bc00000000000000000ba80000000,
0x10000000000001da002b300000b01fe6be02b5d0d001460000000000290004ea5b00000000007fdb628400b0870a39fd000000000000208000b900255002d300000898003b59f93000000000024b00000000000000000227994005380019d89175400000000000000b8000456980050400002c10000062800000000000000000,
0x10a41a71c00000000000000000000b41106800000001a8564000000089400000009f80091800000003c48b00000928000000000000000009c400000008a400000008b40000000ba55d0f000002180a818000000000000000000390885381c006b400000009ad420000000212abc0000000000006198b00000000000000000000,
0x1002d5002848f800a1c0054400a18000000000256000000000000000001a7a94006b0002b4002640000000000000009b00073b50009b400000000000070000af0000000000000000000000000000002bd9601e0641600000001171f48800000000000000000000055ed002010480d000000000000000040000021f024060002f,
0x10000045000000006d4000000065e5a42c000000015984000000000000000001350f47f0000085c0000000421fc00000000000000084400000006229100000000000000000000000000000000176af80000000001a0475bb37513a7165000000000020800a32ca00000000009023d20400b8c6a000f70000000000000ae000bf,
0x1000000000000131000000000000000001e75c5db77800000c359aa9000000020537891000000000000000000004ac000000057dd5000000000000000604000000017d770017d16076000000000000000000000017811c61000000000000158000009f400000000019944000000006e1110000091c0000000000000000000000,
0x1214009464105c040017e05104000000000078400000000013b015e400000000009a00000000000000000066d9c52800000007054f0024900000000009c0000000000244000005562800000b1c00000000014c130f0000a9330280000000000000000013402d390000050c000000097cc484c00000000013282e1a00000001b9,
0x10d4902dc00000003f8504a80000000120306005b1d44078000000261803199d570019a90e7c3515443c0000248001a10022a00115536c46d0430750a00000000341f82b3ace48580040000511c5840004bc000000000000001275cd0101d723880000204138f40000000000000000000002292000c00b00a000000000000000,
0x40100813aa092]

noncomputable def c8_K : List Nat := unpack 10 c8_Kw

def c8_P : List Nat := [
0x11d84d1ac002989d2880224975385dd44926020010000c029444bddc065db12d7400c6a14d7300080218842b47d5e4832b5723781d440c25089102001000070300502d744ac1d4417137c8302c060017501c052b0c5768e17640b5c0af7600001c055147c5e1d7065d6009d5000841f4535cdd4024004f4fd0304f002375bc02,
0x136414028e142d2a440c2020014f5295089103412002378140774d747b977020014c83003425595e30009c0290027576024004e4470302f002335ac1f4a0521a81e78802248002b4a62889d0dc845ac47289e14e176279e02700402400599df590250023302cad299070352c4a0521a81e77802248002989d27cad289e149c1f,
0x1001a96c010ac126515e644d75020010000c02ce0ae063081e500c6a000a62b452039791f17821cc321531205305112f5252e534ff53ce300007030052b40a961e40a4fe001ce73410120af080e21312d000ad274a600c45098d503ca20dd074b0a701d0a050d80d89c01164094005ba338160101dd30340b2b4047bc360152b,
0x101974048ad4b0000340b8cd07299eb190ad5c8de0751030942244080040001dd80300b011747c8263540f2883741d2c29c850141b3781d2b0062700444100590255d0120016e8ce05804077600d02d32050d80c50b01c005ba0501c0b010a7214372709d28c0329c090016e5a9002b40a39de90acc4001d9748100f9e808de7,
0x17a81f4a00232000284532880d2c85a21810121cf319b92c5cc31c0539000350be34ca01b83f5a57d4dd7c020010000b031047c17b1717a001ce7641124d7b1717a0403e73cc674c36000d8351d9010e65e47c5e0ac3140001d455d48621080015a12c056404100f9b4141d3078d9050042150b01c005ba0501c0b764bb29ce8,
0x1034ce2cc9d0dc520390039cac190de27dd9399cf319d30d805278a7024a300c005b96a01c0a360d434c7710111074ad3940001c0a010de27cc20200150891034125d5710000a2b110100c20200150891034124441d5d4c537c832b40e14c0d280e400007298a234c052784804493730517601b73c3201026000d437cd328c94,
0x15d1ee749ed01535361ec0186c5bc02002378ce058040b2990b7d04129c070282b418054280c0016e8ce05804061b02a5453347d34020010000b030ec408382ece83b13376132540330016e8ce058040702ca7035f760008005395fc0d7ac0002e33299071057c020014d83f0345a001045a0e9324572c010121cc31dc85f8a1,
0x10186c41c410016e8ce058040b298d8011f50400002d047cce95a57d0000b41010250a22780001ca6350df014d34d8b015901040486d049730c7224b42e8383482e134af3b102411f0080e203532008c82840d74c36764e628c2673cc63540f0186c41c411480e0016e8ce058040b298d82b4047c52a020014f529035ef2b006,
0x13540f3641441c1628c0342c2b29c0902df80186c5bc025ac1f002378ce05804ee06cde075d93a110400ba0e1744acec4080d7dc04214a67d8061b16f008008de338160102df84ac0d0497540111074df4d8047d4d90510b7d0d503d07104d20b8061b16f009047cc008de338160102ca67d8065d1f2035322b5f1764e63540f,
0x1225042342721cc3020015541c53ce30000a29807010a16d00c6089506d371346b00cb5000a62848623089411fa069f914181000a12308900cb540d683a4a1329050b80002807010d21b4e1440405d4c52b40e14c0d281035a0e94142e34c9e0000a298a201c050e4e1440405d4c52b40e14c0d010ca281035a0e94142e34c77,
0x116d0115cb0001d26d4111e0653b438225840000a01c042e8a74d0080051e0a80d0cd514e000028883b06540d683a400028a04103a0e0ec4e0bb124894108730c8d09d4f3a9551091c7ed2260c09001500cc0c609b5404572c0100f9d8190ad03853034de27c050e40087617028a628807748a17fc2a5453847d343b4382ec49,
0x12883741c4129c3100233018d802c9d2b4044f43728c262b00627004354085d0125902541c41015350302029c070282b362005bc02002378ce040190b4ed2a020014f5290023742c0c080360143936414749ff28c0342c2b29c092803a02c10414280016e5aa1d85e057f807b45fe199fd0020b80013131fc0cca0002007fc12,
0x10d17380c0002d0e1e43303102545330000b3b022808ed0850110c007e9e602c07814b52806e008923486d220652709d014393b421404432fc3b3540f01805234273c4cb41c1628c0329c090016e5a954805fa799eb0294460c09001231080c070008755515825031025953a001003b00b80a010d5390020b810120d42635408,
0x1440402b423220650020a028a6288ec820af130b4080e2008c81480e000a6288892b423054df20d10100008280a018052b10539cac1010110d11060005b96a8280a7e8078247943c87374a175ccc0acc4044786d05074c1e01031298412e852364114180542d3b3b02201e05002378ce04805fa79a0802e1b81008005402d80d,
0x10ecbe2c5ea199b8288641bc242201216c111e20103dd30d8d41dd07058d21b4050e4a7024a300c005b96a028f001db57fcd84f0661906f0485b7f8194103a34c6e2840d1480e2b0eb2fc2935408364117ac17804050020a028a6428a2418f0018cd191d9398de0540541510100008280a018d8350ac3ad84015052ee0601c18,
0x116c00801f47fc97399d81900520c0037cd8350ac2e4c20200150891034125d5000000b4400b0ecbe1b9ea170d503c2e1120016c1312a05050d84f1fe0a1040e9b4124a10348908c52038d21b4ac100ba0e1fa824050e5e60851106006334ec820f132d07058a300d0b0aca7024005b96a5520a028a628c6081c007ee0404c4a,
0x1078a4080701448900cb52344b3c0177a8661906f0485b7601b7f819010ca34e0d3540880405410100016e8cd5402c0637c89274a12acad529064220c6ba0b2d5851688639e0a0403e2093e74c1e7601b73051140a40113d07c763641100c6a42c0714c0d2982328c940016e8cc0b018df2249d284ad528d434e0d3b0641bc12,
0x1748537601b6d0500113d2b006270042200a5d0125902554033002330180b7e8d82ecdf036350f8111e0006d5d97485384c85848b6844000180b78805530e9ab610020014660f0021339c0cae5060a60e720a57358633867280134013a5a05a59025001fa0180b014103480d8503e74c1e044933641173c3242c072887629863,
0x102400540330302029c074280c810358281537c943a94134819791407fc5b0b93f5bc02410104400b0023702ca128c8c019eb800d404a182901f1d851224032d40028889230a10b04c04835804058140c828a641c1642c2b0016e5a9540180a33e160200147615002173ac0c9ae140449334c9473c32354082882341c4129c1e,
0x10000b418a301d5262ce6628de055e06260b1306462012861ea85cbf42c04098d5022010156f0091002c8d12cac01974048008de335500b418a128cf1034068e10a0200148d090021d3c40c2f14352908461872a84d270042200a024005c83459025540330016e8cd5402d062840637ce72b40d62d4253cea21904471072200a,
0x10404829c07730514280c34819810357fc5b04c4c8281537ced2b006270042200a5d0125902554033410104400b804050016e8cd5402d0628406015ce2f80d6721939d8b529082200a5403327004590252a84d5c8342b0065d0120016e8cd5402d0628406034df3b44c0485b8040f350943781d828183482e7f828410104400b,
0x1028d00a1040e9ff1bca10b06519888195eb510ed085e72ddfb1286128c120d6053b8a300c8d09e0a2980633d6f0096b07c008de335500a8061a2dc6128c120d6053ba001520a061e6085fe0a104040ec0891002c008de3302c073444c0485b001ff82e001503504c4c002008120b068ce2347a068956e0b21346b1688600c45,
0x1028d0002378cd5428a04015d2804a1874173c44b7a8662302c1910c220968221b2e85279cb77ec4a184a33b02201cd1028d0002378cd5428a04016012841387053760646d0492b40e2242c14c0d2803a74c3641428364147fc548101a8061a2e8a73789f01439018cf828a62342728c0342c2b29c095bc025ac1f002378cd54,
0x15ba3301a0041c8b15523108f03bd54874a004c09001681680c349d3078040c4d9044a6104a32100a0590b4ed06016053b96b07c008de3301a012e980020014e57f0023341c0c348293c44b2f87a230896e0b2140a41690d07c76758a10403e00c6a370877601b2b08382545378150d53982c3504e1c14c0d438794400b01cd1,
0x1518100f9b514dc8295d806dd3078044f4a60dc008cc0602ca2360df2b4cf27547324572c010121cc31ca103452039d30d9cf318a70c5c85f8051ec00350a2360ad33cd3271481a00002d0063577020014c830034255953a0000b400682e0332801312800802047ec710c4d9044056310b01cd4878a6104a32100a0596b07c00,
0x1590250302029c075bc02410100023789c068000b015ce42d8e08cac0188802974049500cc0c080a701d0a87cd50210722d6f00a012e8008de3389c0602ca28808a3ed0f7d097020014b50e7f8190342534d485940427547338677ec712b0b93781582c1a364118140c410104400b4018d0023389c06800d402ca242a1f32457,
0x122e012e96f0096b07c008de3389c068bcfe0a10604493720a57601b33867378157ec7182c1a8140c42d8e73c320102628a204018d4400b3540841c8b5bc02804ba002378ce270180b8848616cf204048730513481970cf17fc97324f07d48a3ed49258bb140700846357cd300c454b1102b0062a84d27004024005d0125c834,
0x1130b43299200892711912709d1719022049404430403e6d4537398f7ecb874c36350770cca03641404c4c8101a42c2b3486d2e8a7760643789f0143928c0329c0982818440400016e5a807029593f0922b2006522306e22008c8000a22348e14e2a334f1154090020b069231080c072050315433ca300d0b0aca70240b88507,
0x10016e5a8070280d3c08d2b54f2bc206544c2d0aa3cc02248881950f1f09c274ed086094310110de72dc65199fb1286128c120d6053ba006520a06110101588a5720d1eb0ecbe174050e4a300d6b07ca70256f0088c2a0f115409001231080c071543400b344008de3301cfc248ac8c2283d2277be262454a0c625075937de24,
0x13f59a57cd358599230a84b1104b9983c4550240048c420301c550d029c0902cd101a2f5bc025ac1f002378ce2989e3e65c1c8b8508b4002349624c038c4440bd4d04c4a7b62c814143cd963613c4954c7f8283022b5594b4103a7982123a2a2840d6d0493b0657e8431480e22423400e742c2b2e8a70143928c0329c0902400,
0x12e4a3250ce19cde054d2065001a11002d04040008cc06350d8829fe7e80b5459c73c3228823010e537ced2b006280132200a5d0125a05a54033554ef0302029c070282b3540841c8b5bc02804ba2fc29002378cc063c10b8d1501b86900231898155a50c19466001ea824132ae33076321346b00e3124a302b54f25d4e2659b,
0x142d3b3540841c8b5bc02804ba3c1113b0224400b40068002378cc140180b812370c4051eca608c9d51c008cc0602cd837ccf2b48928a36198646781216df425dfe545fb1c40a6760b068d9046050310b8d1eb05d6b07cd50210722d6f00a012e8008de33018f0444cd28c0329c090016e5a806418f042a0a0299d51c9c520ac,
0x18de33050068ea385544228823488552b006280132200a024005d0125a05a540330302029c074280c8123741c8b5bc02804ba3c111002378cc140180b8e5060a4fe044937601b720a573c320102628a362200a5402a47c3c864720e498874bc02001036352e85279cb7184a30485b2b0b9338677f95137815364117ec7182c1a,
0x1542278f86e44a288f4708f0148ec008ee378ce821102f17013132013ba041ce0a06110101eb0ede6084ad53cbe174ec1f88c2a2191c8f115439260090011e1f61d159231080c070050e554340a300ca70240b344068e96f0096b07c008de330523b2dc6128c120d40079e0b8107315409001231080c071543400b8e4f044400,
0x14441202a4e03cd41dd070596b2a4a32f40590600150d20b9fe0a1041d409001361d0a7024005ba3001e0b37c0a3600d3505e41a404e447024000000a034a25aca91790603d3911cd40996a00c090000001c0a03601010a32f45e4e4474180f5a8033513628839024000000737c0a2980d34e01016418fc7067c008f63205461,
0x1688a7214005b807814df02e015796a360a1274917d40468cb92b4373540f28d520000737c0b804d8274a6419a210d0039dfb2e0ac650332820103cd41dcd21b558450056852744d07058fd6689390c8730c854c4814c1444bc080056b0bd619095b6814f38d4d3fd494b80d350d9051743850b0acde074005ba30880078160b,
0x14e05e5a88441952024000000702c0d28da4210a227906688a73a1d806c0468df492c30929f292490550f89209c010a004d584515c91d640c1680fcd90512744d2b919331193715d0b080080056b0bd5f54d6f008d20b904040008de308b22089007814df0480b804bb0324c914fb524c89109665c506041c52802248a321106,
0x1814df02c05354aa0000702ca35542f5a884035a4419520000702ca32aa4f800547f8284101002a4e5bc023781d002378c22c8822401e0582d1104a520e0ec088bb934008c22c8822401e0537c128dc0b8064f06c04215d93a0a60dca3690ac0189c01174049640940c9316f008008de308b22089007814df0480b804bb93447,
0x12200a5d012540330325129c85014d528d557d0ec1906f7f828410105bc02002378c22c88007814df04e0102e5368c905509c010a004d58451640c1680fcd90512744d331193715d0b080080055f54d6b940a3554053556f008008de308b22001e0537e0102df5032513a0a6279d806cd20b904040ba0e0ec088a3554005b807,
0x14787d28839032581480e29c090109f2b04002c0b37e57446565bc02885a689655002370522a8c22c0e8078160b971a517a54001f9790136b4773486d3540f015a141c1621cc321531205305112f5ac2f53ce3534ff5252e034d4364145d0e142c2b02e538004c04a523781d5bc02002378c22c8822401e0582d11958232b006,
0x10280c35a5a0d5ae002058281245d400b84404dad795ac3ad07474ea2e15a538c32193706895220962e838798213b07e864720e5ab87e596c9aa4954c151a95594b04048239591346b73c3200c453540f73051800542707b719a841c5e3482e7f828338b3331a77e1584e44741075400603f9575a803024004d8744c85f4c156,
0x1220966d05000c452e8382707b719a83b07e6e47a0105d86472230a82fc3b0e4983c4558745648c424787d024000001401c0a2b4a6034cd33deb2e155975aa151a9001c76c81196d3c3c4556d0492e8a748c422242301439550a628c032b04029c0902400030d602c0b444180016e01e0a361ff5a9b92996b0bd55070005ba0a,
0x1009b06e4b174c362e8a70155b2fc3b234273c4cb00007028ad298d85cccf7ad546c4cc0acc4759af04478371166d049438f3224952ac7006cce14489084631346b2e8a700007028a65cc8c011d2009b04590e3ccdd454ab1c0512242118c031149c1ec0001c0a2b4a65cccf2300556ca2090880465b6cd5a21937068951346b,
0x148c424787d024000016e050070280d34e01048ad5565f3a91c41d4e978ea6b0b8975546c5ea198641bde46b5fe0a0ce2cccc69df8561041d500180fe55c09001720d1361d13217d305580c3581245cd90510b0aca7024ac1000b02d110620b9716f008008dc148aa308b03a01e0598ca209088044786d049224b4134af080e2,
0x1052308b0075ba0402a612f4a22a40556d6a2988d09d5597cac101110620b0d41312a001c4d20b8ce2cdfa10d041d50018009001720d1361d13217ca7024005b8148c22c01e040280d980b2168866e47a040482fc3b73c327a85c730513540f0b844010bd41c5e79821288a94e4473b07e5a94f86472230a80e4983c45587456,
0x18c22c0180b04cbb41cf3032652bc206544c4b402248002889d2aca6265b2816635bc02002370522a8c22c0e8079e47382818798214400b3b02202a62000148c22c5b807811b2984005b8148c22c01e0402a620a1ff1bd040e865198a10b1eb51088195fb128ed084120d600069e71cca300c8d09e0a3596b0bd550700d98000,
0x13c95c7b264199b5418052e852048358001a79c735bc023b02200237052308b00602e0482cf428824220111e1d3078a6264aa455b4140dc21db91e804176092acbf0a5eb05cf112c8c0b088029500a91f0f2191c89c010a004c396ad640c1680fcd90461f6d1331193715ca32110b080080056b0bd256cd550710e1e4008dc14,
0x11a000052300180b810a2015d9749b612d551088c0b122154a004c880280900168169500cc0002ca23c40d230ea47107539423aa6a2e15a6ca6909088044786d0502197474c1e0103112a683641107c7642c0700c6a2989914c0d28c845ac474e05e2b0062a84d280132700426a67024005d0125c8345a05a5902558a6603265,
0x1008de0551002e0b3d0008dc148c22c0180b810a2015180dc9c010a7079640c0d9045331190b08008004008de2c0180b288052b5d30326d029500a8890b11f0f0a004e191c9680fc399b13715c8d12e179ac08005550700d230f005cea505ea171e45002e11013129fa19ccf295c9325e614857518bb140100f9b514cec08900,
0x135408000064060437ca3418d79c0f79bcc49b89264c1c5284c4b402248905509c010a70c558451640c0d90452744d331190b080080055b6800d3d405460008dc148c22c8800602e0428a711748c0b0bf0a4a004c88028f123168169500cc000180b28804034f5044d80790b01ca608c88029500cc0c9b5d26d8ac20dd806d6f,
0x12b0062a84d270045d0125c834590250302029c074280c81272410105bc0200237052308b2200180b9e8d3579494b1b7024000000b034973ed190f50635ca29c4de0560b3d11002d001a0008dc148c22c8800602e049c85e024004e4470302f5a8840000b28d070f4fe0a106720a5044933386773c327601b7ec710102680405,
0x1465435794e55027529b8258bb230892093e8140c0240000006028a64280d41402146763c85a21810121cc144d2065ff25dcf0ca01014d5021071793911d6a00c09000000180a035057d005708a39d0f21688604048730513481970cf17fc97324f07d48a3ed1973c32258bb010261407080405354080846341c3d00c4528899,
0x18140c42c2b7ac173c47f0016e0180a035014160a9dd9d41c1642c2b0016e0180a3c20a5aa75514354e4132ac00811ea8248d109221555432c09000000280d3c47f154f00a523108be1e95409c09000000180a034056e48dbb41a828cd8040541c165aca928e7470cf101273324f07d48a2d5853edb73c45539d874b4d348c42,
0x15bc02002370522a8c22c0ea8433d6b0bd550700d9e0008c22c5b806028d811d381796a059060160006a0a9dd041d50018009001361d13217e050310b0ac005ba308b0060280d9e08737515438f32ac70146760846300c452707b338677ec712b0eb01026804053540841c5e288a94e4475aa7529c09364115c834024008248d,
0x1035068127f35d070f4a29f8de054a004e0b3d0cb9f5680fcd904605030fd9f13715d0b080080052f9ed1002d001a00a3616f008008dc148c22c8a406032806445c640100f9ce63dd8190d42e4ad039c5648a70c5d30d85303405460de0551002e0b3d00a3616f008008dc148c22c01a04360ca284a29f8d802e7a01e79885a6,
0x1288a60348e0310b01e04460a608c043d4a30f506a04ac0188802974049500cc0ca000a3616f008008dc148c22c89e2901a87639cf0c804098a2264a701d0a032049fe01014d50209c01164094aa1340a3616f009720d0008dc148c22c89c0603506a04f50151828cd73781582cf44400b40068028d85bc0200237052308b006,
0x13486d74c360143929c090016e01c0a360a20311a1102f170132adeb0ecf112cbe1748c0b088125b514dd8190ad0dc9c010a004dd30d9640c1680fcd9051331193715d0b08008005550700d238a721405354de076081f0ba0e1e6084a32a91002d0e1e4ec0896f008008de308b0078140ba20232b0062200a5d012540330000b,
0x1198ac10064679110601216df425e0b352012f4de27ca7025720d0f11fdfe0a1041d5361d0090000c0bd6a00ca2574005ba3001c0a360cf012890a1ff6e5041d56b2a60b35009001361d00c468de27c050e4a7024005ba3001c0a360a2574642b40e7645314c0d6d1822803a414287fc548040f3507741c16828d65ac2f3789f,
0x134ce44103a2842c22096000070288c288bb015bb6e83fa2c008f63605297a2803114520389c1ecac31404a249966cce2cd61665001812e66009001740493217c0c0bd6a00ca2574d90510b0aca70240ba22046c806a1e28a1a26a143aa122d2fa313da2ba0c3d2001518633a096f008008f63b8de961748c2a0bf0ed546c5ea,
0x101c0a8168f2e033a34131320a299ffa320103cd41dd6f2fcd90510b3dca76f0d21b4056ecba0e1fa10cec1f900180090013217d1e1f48d09ca300d07058005516a8b21801c0a8140da3854829b90016a01cd85ba007fe8c3f53c5796e0ac09000000280d42cf75790a0513d3f4d80c56e024090000001c0a8140d010a76f02e,
0x104c4a8007120db82e838798217e84352d433b07e4006046290024004c85f4787d0304f5b8d98168f41c1628c03234273c4cb002135516a8b21801c0a6f4287fc6f4103a194662842c7ad44220657ec4a3b421048358001a79c73828a62342728c03001545a80702a045b8d90510b0acd84696f13c0da38a300c005516a8b218,
0x14cc4673cc63c4bc020013540f0348e41c4129c85014d55bc248107380054828183781d8207c798213482e7f82828caa4400b438793b02241010029bd554565ac1f0021d8ce138b21801e98578090010aa453d3f40c13c0002d6f090a41453e07c7600c6a14c0d2806e2fc3b2b0407a85c3486d444180b8443540f015bb82c73,
0x1098a2a48a01b8000180b352007a8be2748934ca657c88094a2044da6d0502e85279c440bc5c04c4c828157305137c836e47a0105d2b4372302c3b0224400b0000602e007a8be2748934ca1298a2a48b216886001b873411368440bc5c04cab7ac3b2f85d2302c280c77344804493760642b4372200a270045402a5903047c3c,
0x1280135a05a2a84d5c8342b0065d012002335500602c0d2fa006f9517ec7182c1a364118140c42c072995f348192200a7fc97270045402a7d48a590302fc297ac17804053540847c3c3ed0f4cc463c4bc41cd2020014b50e410105bc240021d8ce278b2180180b032932541b3384d1ac032d48d1e9b836810121cc145cf0c804,
0x1168ac01974048008cd540180b034bfa50a175ccc370870acc48248d044da74c1e730517ac176e47a36411010f53c48c2302c42c0728c3d29841418058146c801be438795bc242200a54033280135a05a002335500602c0d34cbe58007298994280c28c328101a7399c82815010e537ced3540841c8b4400b5bc242700459025,
0x1230a22b49d285c1141b514cba149d806de7110de0542f1720b0d4133e1d3079eb05cd9044f12310b01ca30f4a6105fe0640432906016051b0d3582006f8bfa50a004d681680ca4d6f0911002cec0890404155158008763389e2c8600602e99198641bc007fdea04cf8394df3b40542d070f48d12ca2230f00a56f090a004d68,
0x12081934ce44103a285c17fc977d48a2707b338673edc02b0eb010317ec7182c1a57cd3298bf364118140c400604b11042cf7024004c85f0304f80405354085b8cf41c1628c032342702e9901e988649a8b4ad5ac1f5545689950849bf1ac818c861870ac1b912052978de960023d8ee9a49c1f1d84da54031a853034890b000,
0x10acc437087044da74c1e8248d6e47a364118140c2fc297ac17438902308942cf73c47f024005008f140a40304f07c765b80900c6a2980e14c0d280e473051348197fdc28040541c165acdb0023a01905028052b4a2a707f031533c017579c07a8f83e88a0485b7d0970000602a007fdc22a40c0bc00028a25acdba68008f63b,
0x1135722d941374a004d680fd3715e311a46f3723b2081416008004008f40602cdf4180c288f0a79c341c1628c038ec825ac1f8c861050580023d01a0a4140aa8cd65bc4f0369d000068290502a3a2890670e9c2b0eb01031298cd3641142cf73c47f354080023a01a0a4140a289060369d6e83fa6e3b208008f414160cc758a1,
0x1038ce19cac2e5fb1c4d9046050310b082362046a26a180f11e0a951028890b08d12cf0a7853035001a0d50220101555070a004d680fd3715e311a46f3723b2081416008004008f40602cdf4180c28a9f20c04174ad4208c0b0880289c011500a9640c11f0f13311a1926a2d2b46b20637444bf0a6321856f0914b71155070aa,
0x1550ed28013024005a05a032a08c861050585bc240023d0180b37d06715082200a270045402a5903047c3c4cc468649a8b4ad1ac818dc202b0834280c01026810d728a9f280132a84d5a03f5c8b64dc57504dd020015541c52dc48c8618c4691bcdc8ec8205058400685bc24354080023d0180b37d06032a01ec040c49d704a6,
0x103404328a00e8d371905a8ca300c0ba896b07e32186311a46f3723b20814160008f40682961a845a435d6284100f9cd618dc21dd3078d358209234a004cd9045553bcbf0a5eb05dd806d681690b01cf1230043d6051b00c348a6104a30f60022d06714de0556f0911002d0e1e63218414160008f4068280ba885548c423c0ef,
0x1080a701deb4fcd20650a0302f534aa135ff1501313204069ed571722da01014d5020f36d1413750734808005256cd550723b20a1ea907067d040416f0900a46d6b07e32184141620a584008f406031c726d0a0320406a0101507058005a80682c0a46c4f034f75b82b0000a42c9b1d409001361d00c13d6e024a6038ac41453,
0x1465c23c8962ec5a218501c0101202118dcf0c803114a2238a701dcc144d20650a03004395ff15204068df71601014d5021040416f0909c01164094aa135720d0ac0180a46d6b07e32184141620a585740480c71c008f40641aa512c8c42cf00a404098be57ca2264880289c011500a9640c11f0f13311a1926a2d2b46b20637,
0x12649c010aa135640c1722d93311941374080040d238a72162d2b405356041cc6b2060a060de075e60856f090a32aa373451002cec08a3b20a3218414160063e4008f40b5881934d607fcf8554ef2fc297ac17048353c48c8146c28c3d8008b41aa5031c75bc24410100291b829615ac1f8c861050580023d018f93c0c83c4fb,
0x1031638649a1ac81050588dc025b9c80023d812a6174bf0ec8c2a1ea235543660505005278d8574a7024a300d6b07e321850b26cf11fc0b58a081f10e2414023cd20b8063e5041d5361d2311a46f3723b20814160090000c58c008f56e72014810d93611a5bc4f5541c018f928c035ac1f8c8610505842c9b02d620023d03163,
0x102966aa00900142a9e3d2b8004400d164c40a8cc04478758a16d05074c1e011bc36414812a62e8383b07e8649a1ac81298bf8dc025b9c83711643890024005008f4787d0316342c9b02d62018f9050588ec820023d2b9450d5ae82c7304c4a8207c438905008f8ec827e843400604c85f8b4ad79821018f93b07e024004787d,
0x12d01eaac00224a327003ad5271346b07eaa00c45000a62b4a0276b42541b3384d1ac03114880289c011500a9640c11f0f13311a1926a2d2b46b204ac0197424543594080063d2b80002ca60323623015474de0021c8eeba5903f47015aa63d2b8008723b378ac1b9120021c8ec15aa4d65bc4f0345944418019c20020a801ff,
0x153ce3534ff29c075bc248f4ae000137880b018df42cf139c0cb082328eb7001e202c0637ca65314e3848c2b4ab04c89216be1c02118c51ad803ad49dad0a141087508ea505e46945eacddaac8afac5a9ac1b1abcb7ab81124ce9ab5d806dcf0c804098d5021070f40004de202c0637ca65314e3848c2b4ab2248528eb7ab04c,
0x159025032c229c073e88a3998a3c0174280c3781501c185bc244400b029667fac17d0ec78189805b578ec01910c7a8ab19ebf04917002058260a47abe211731f1702200a511265402a44ebd47c3c836bc864720debb0e4980551d2a84d5c8b6504dd8eeba1480e2b0065d09150d652344b84eb9874bc8dc20382b8020015541c,
0x123089354081407041c3d08463288c83481901c28410100000b29853551fe2ac02b14f270cf116886324f0040483ed1973051258bb34819140707fc5473c320102608463804053540800c4541c3d01caa2a84d270042888e5c83459025410100020b02ca62b40d3e870144bb0846300c452b0062a84d2700425d195d0125c834,
0x11482528811369e7111b92c42f170bf0a5eb05cf1301cc31ca1034a3726180f11e0a951028892d0051ec4d2bc9d11420388ec08852038080040002ca62b40c8d812018d333c03b10720e4980551d874bc2344b5541c0000b2980c8da193c4c0020d4099070f40002c06010a3724da6e47a040482fc29730513c44b73c3201026,
0x1034fa8011f8291e002058240b298ad8d806b1d5f2fc29220963c50a2e852870de79c447ad3f8e8dd0bd4d500b67b55c2707b354085cc4d3cec6011c941c3d2aec523959288c800ec4338677ecb83481901c280cca07fc5404c4c410103b022400681480e48d095541c55ec302001034fa0020b02ca62b6368011f125b5220ba,
0x147cec08852038080040d3ea0a478008160902ca62b636b28800f0be8cc410551d4180f2345d3506e0149e3482e4101028caa0000b2980c8da0101ca08b4beb20800f0be0551d2345d014962e85279c440bc5c04cab2fc297ac173c4c08b0468603c4c8304782a594045440a274372242328c3d418058cc6c3b0225bc2402001,
0x1044786d0492840d2242374c360149e798212e8383482e28caa364140180c42c208daca02001034fa1480e8291e410103b022002058240b298adb32c90fd1c8f4ae00237051201102f170132ac00825e77a9ca1102f170132adeb0ecbeb20f13022c11a180f1320c11e0a96501151028a10349d0dc8908de6084a32a806b1e00,
0x17601b3781d44059024004c85f4787d74c1e8dc020304f010315b8090000a01cd829ce02b46b204008da2d054df35404214de074060310b01ca6b30ac0196f0911002d74270008160902ecfb2c0d048005d09c59408005422463d2b80003174b2c691bcdc051208ecde874bc3c03b7a9ca2f8b18c0576e0a24d83f090885a413,
0x10143941c1628c035ac1f8c8800f0f68c0d4371163781d43890440593c47f5008f4787d030015bcbf42c9b29ce08ed640fd1c8f4ae0020982c0a01cd805008b402e4103a34c6e2842c2fd0b3558c2342728c03554565ac1f870988c8800e0720f0be054df8b060404b38607e2206533ca53b438724c92ec5015cb06d4530403e,
0x100c0082c0a01cd8230a3406cd2e033280131300082dfb801cb00ca24696b0bd6f2fd0b26ca738000028073600c4847e864723b4210e49879dca874567ac3b550272f8b1230b56e0b2220491690d6d4530403e759af76064008922ac992b4e72709d404432803a7ecb8414280cca07fc5404c4c8040f3507774c362e8a73486d,
0x1125b514c892d5d8190a00e8ad115050a0026c1ff151d30da012f4ba29c05b389c27501b34a7381720d0de075101640c4840082c0a01cd8230a359c382ec963b0652249506cce1346b00c452b0c55d09c0000a01ca62309d016ce56cac2e4042f4d503e0072cce2cdfa10ca7381720d0de0751016507178090013911c0c4856a,
0x1024005c8345008f5bcbf0312129ce043c7c364140180c42c9b825220020502968b540081609489578aed43fd581a6d37e6d285ed10cca07fc5404c4c8040f350773486d41c16014395acdb28d672342755456870ac1b8698c0d43781d052d044059024004c156031215bcbf29ce0364140180c42c9b02ecf8291e00205826d5,
0x1022011b10710632200bf0a5eb05c3c2f81537cf13022c11a180f1320c11e0a9650115102a3708008004a10349d0dc8908c0d2390404052038ac018a701d6f0910a030071f2094890e1e40a5a17427000814a2731cb8040f7e843350774009d3486d41c1627499014395acdb28d672342755456870de828182a8f38e89044059,
0x1018a604dffb601a828158040537cd741c3d4400b400688144e0000b018a3304208d91f034fa82ad78040541c3d289cc29c074280c01c7c2b0065bc244387902968825225d09c00205138197fc6f34c94196d63781504917410104400b3540801c7c825224387941c3d02968289cc0020582ad73e1fe0641245cd31ba0b47cd5,
0x1428113c029361482f86e274372840d1480e8603c020014782a0348e5440a224232b00628cc133867400687ec4a34819410107fed88144e5d09c0000b018a604cd4b656989d0f051203e88a8d8c07d0ec3c0171906f7a8f84b50e8603c4782a5440a224238c057020014d83f0348e5a4132840d1480e2b00628cc15d09c0000b,
0x134c6e04ed9804053540841c418c8800f0f62fc29054df3c4c0410108603c4782a5440a224238b0464c83059404274378c057020014d83f0348e5a4132840d1480e2b00628cc15d09c0000b018a68dadb2c5b8288bf0a424220f1428111e21c2b1d30d86e1a4d9044144810b0812342408004000180c8c4046d637b74208d8c0,
0x13b0224387974c1e010313641142c075bc242996a8144e0000b019ea5aedd6d049014962e85279edc7ac173c50a870ac1b869051208dadb8c0574d83f5a4130200148d092840d224230348e1480e3b0222b00628cc15d09c0000b018a65a923001ea79edc2dc6128c12b6a05138007a9e748c440bc5c001ea79c12b68197fc5b,
0x18144e0000b01814b80800f0f60556989d0f3e88a7d0ec8ccd21918841805048358001a8c057828154d83f37c1b5a413764532842c6d050220964400b74c1e010313641142c075bc242996a4b50e020012344b5541c0348c28cc13c0177a96b8144e0000b018bbb7ccc0aede04478764536d050758a12e8523708779d238248d,
0x12241f1d8031a853034a004d680fd3715e311a46f2b014b808d12e1d2f008005550700d230f005dea5aca3304ac019742700002c06b84800f0f68c1b68ccd20348c28cc13c0177a96b41805800717e8674006833ca5724c915d460403e6d45374c1e7601b010313641142c075bc242996a378154400b82c73798523b0222eedf,
0x1550d97a88d29c095bc028d8df8b060404437ec4a3540f048358001a3482e8207c3781d828184107543890440593c47f024005008f4d8744c85f031cd41c168ed121bee202c2d8144e00007056305aae33656f13d550700b0b6051380001d6a031cd26c0b0b40042dd01ce0a061e608406b851002cec08a051380002c2d29051,
0x18dc028b0605b80940443299357ec4a010bd36167048358001a8281844059024004c85f0302f5a8032342755456870ac1b8698c1ce02c2d8144e00007054a3b96e400007056307380f350948001a3482e3781d828184107541c5e44059024004d874288a94e4470302f5aae302c2d8144e0000705630b905d230a82fc3b01536,
0x10b08d09d5515a1c260381ca181f888194bf0eced084d503dea235e71ce0006a081f20a0610e24110164f11fc090014023d1e1f40c735070596b36e3b5903f4701573c0b0b60513a3d2b80001ca2b9ee600007055cf26a186f46b2062d37e370096e3656b36ca3b955515a1c2b2126fc6e1a63073a051380b0b40001c15b98df,
0x1415ff59a0b069cf0c804099e748e0923601014d5021eb05d0717910164f11fc090014023d361d13217d3911e3307c0c0bd6a00c0b0b407188d93ee051380028d240450b7400718800364fb10dfb12900180120d62d2fa0a0603d20110164090013217e3307c0c0bd6a00ca2b9c1573e051380b0b40001c620b8d31b9040e8a1,
0x182cfc0580b0b56b5b00041d2536c0b0b4a3490005ad6c2f83d200155a6274412d34d5e538962ec501c0aa454dc21d0e2423b37a1d1595409c8c3381a25488194ed148bb141b522025ba9bbba4c1ba0f3659255315652c2118c4d1ac8e5640311452038a7079d20fa301d41124d050662c1809c275d806cd32510135cde054ac,
0x1bb510164f11fc090014023c8c2240c13c50291d30796e0241f1d8a6038031a80432853034a00e8d37190570c0718a0513a0b3f00b0b4d93eca3490acbb107494008eaee59a0b3f00b0b601bac007ff003acd57440b0b407188d93ee0b3f0002b2ec014071890749400806eb020071890749400355d146c0b0b4071896b5b000,
0x179ef913d6ebc000032f23350b7400b0b4a34920b3f00718907494f15b800299d20a407188f15b8002fefd05c07188f15b8007aef133c071896b5b00b0b5555b4005baf009c0b0b5555b400236fc32c0b0b5555b4003c56e15a1cbbc005556d37a3abb800872ef4345b2c9d6284100f8dc21dd806e09234de055eb05d0e241b9,
0x174c0034efe0e80b0b4a174c00412ff0b0a34908dbf088bec00285d31940b0b4edbe800222fb149e7be407188bbbe0003b6fa140045bdb5bdc002eef814dd3bd9d8bd4006d6f706c045bcdebd000762f50540718a0b3f110bcc0037af41640cbc800442f3078d93ec045bca67480074ef60c4d93eca6748000116f48debbc400,
0x41901c627ff00412ff34efe003011b8d5744bfbf4a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma unsat8 : ¬ FormulaSat (encTopo 30905409 (topos9 ⟨8, by omega⟩)) :=
  checkW_sound (encTopo 30905409 (topos9 ⟨8, by omega⟩)) c8_K 10 c8_P (by decide +kernel)

lemma all_unsat : ∀ ti : Fin 9, ¬ FormulaSat (encTopo 30905409 (topos9 ti)) := by
  intro ti
  fin_cases ti
  · exact unsat0
  · exact unsat1
  · exact unsat2
  · exact unsat3
  · exact unsat4
  · exact unsat5
  · exact unsat6
  · exact unsat7
  · exact unsat8

end PEqualNP.Outside.L61253

theorem PEqualNP.Outside.L_meta_61253 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30905409 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L61253.all_topos_unsat_implies_main PEqualNP.Outside.L61253.all_unsat
