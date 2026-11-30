import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93268
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigL (l : List Nat) (r : Row) : Row := l.foldr (fun i r => sig i r) r
theorem sigL_surj (l : List Nat) (hl : ∀ i ∈ l, i < 5) : Function.Surjective (sigL l) := by
  induction l with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj]))
    intro r
    obtain ⟨r', hr'⟩ := ih' (sig i r)
    exact ⟨r', by change sig i (sigL l r') = r; rw [hr', (swap_facts ⟨i, hi⟩ r).2]⟩
theorem permN_ok (l : List Nat) (hl : ∀ i ∈ l, i < 5) (v : Nat) : W (permN l v) = rename (sigL l) (W v) := by
  induction l generalizing v with
  | nil =>
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj])) (swapN i v)
    change W (permN l (swapN i v)) = _
    rw [ih', swap_ok i hi v]
    apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]; rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  obtain ⟨hl, heq⟩ := hT
  intro k' hk run
  have r2 := live_rename run (sigL l) (sigL_surj l hl)
  rw [←permN_ok l hl T, Nat.eq_of_beq_eq_true heq] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigL l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, permN_ok l hl]
  rw [this]
  exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 500 then (match t.seps[i]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 2500 then (match t.cuts[i-500]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 5000 then (match t.kws[i-2500]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-5000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 500
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 2500
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 5000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-5000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-2500]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.cuts[i-500]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
      · rw [h1,cond_true] at hi
        cases hg : t.seps[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin, beqL_ok e]
      exact hn s hs'
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this

def w0 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w3 : Nat := 0xcccccccccccccccccccccccccccccccc
def w4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w5 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w6 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w7 : Nat := 0x88888888888888888888888888888888
def w8 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w9 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w10 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w11 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w12 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w13 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w14 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w15 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w16 : Nat := 0xffccffccffccffccffccffccffccffcc
def w17 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w18 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w19 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w20 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w21 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w22 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w23 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w24 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w25 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w26 : Nat := 0xffffccccffffccccffffccccffffcccc
def w27 : Nat := 0x5f5f5f005f5f5f005f5f5f005f5f5f00
def w28 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w29 : Nat := 0x3f3f3f003f3f3f003f3f3f003f3f3f00
def w30 : Nat := 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w31 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w32 : Nat := 0xaa000000aa000000aa000000aa
def w33 : Nat := 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88
def w34 : Nat := 0xff00ffaaff00ffaaff00ffaaff00ffaa
def w35 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w36 : Nat := 0x33333300333333003333330033333300
def w37 : Nat := 0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w38 : Nat := 0x80808080808080808080808080808080
def w39 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w40 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w41 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w42 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w43 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc
def w44 : Nat := 0x88888800888888008888880088888800
def w45 : Nat := 0x888888aa888888aa888888aa888888aa
def w46 : Nat := 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w47 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w48 : Nat := 0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w49 : Nat := 0xecececececececececececececececec
def w50 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w51 : Nat := 0x444444cc444444cc444444cc444444cc
def w52 : Nat := 0x44444c4c44444c4c44444c4c44444c4c
def w53 : Nat := 0x88808880888088808880888088808880
def w54 : Nat := 0x88888a8a88888a8a88888a8a88888a8a
def w55 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w56 : Nat := 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
def w57 : Nat := 0xeaeaeac0eaeaeac0eaeaeac0eaeaeac0
def w58 : Nat := 0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w59 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w60 : Nat := 0xffffffccffffffccffffffccffffffcc
def w61 : Nat := 0xa8a80000a8a80000a8a80000a8a8
def w62 : Nat := 0xaa880000aa880000aa880000aa88
def w63 : Nat := 0xffc00000ffc00000ffc00000ffc0
def w64 : Nat := 0xa222a000a222a000a222a000a222a
def w65 : Nat := 0x2020202020202020202020202020202
def w66 : Nat := 0x20202aa020202aa020202aa020202aa
def w67 : Nat := 0xa080a080a080a080a080a080a080a08
def w68 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a00
def w69 : Nat := 0xa0a0aaa0a0a0aaa0a0a0aaa0a0a0aaa
def w70 : Nat := 0xa0a2a2a0a0a2a2a0a0a2a2a0a0a2a2a
def w71 : Nat := 0xc0c0ccc0c0c0ccc0c0c0ccc0c0c0ccc
def w72 : Nat := 0xf080f080f080f080f080f080f080f08
def w73 : Nat := 0x30303030303030303030303030303030
def w74 : Nat := 0x4c4c4ccc4c4c4ccc4c4c4ccc4c4c4ccc
def w75 : Nat := 0x505050f0505050f0505050f0505050f0
def w76 : Nat := 0x50705070507050705070507050705070
def w77 : Nat := 0x57575700575757005757570057575700
def w78 : Nat := 0x70707070707070707070707070707070
def w79 : Nat := 0xa8a8a800a8a8a800a8a8a800a8a8a800
def w80 : Nat := 0xaa88a080aa88a080aa88a080aa88a080
def w81 : Nat := 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w82 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w83 : Nat := 0xaaaaaa80aaaaaa80aaaaaa80aaaaaa80
def w84 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w85 : Nat := 0xcc44cc44cc44cc44cc44cc44cc44cc44
def w86 : Nat := 0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0
def w87 : Nat := 0xeeeceeeceeeceeeceeeceeeceeeceeec
def w88 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w89 : Nat := 0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w90 : Nat := 0xfcfcfc54fcfcfc54fcfcfc54fcfcfc54
def w91 : Nat := 0xff00ffccff00ffccff00ffccff00ffcc
def w92 : Nat := 0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w93 : Nat := 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w94 : Nat := 0xffffa080ffffa080ffffa080ffffa080
def w95 : Nat := 0xffffffc0ffffffc0ffffffc0ffffffc0
def w96 : Nat := 0xcc000000cc000000cc000000cc
def w97 : Nat := 0xa0a00000a0a00000a0a00000a0a
def w98 : Nat := 0xc0c00000c0c00000c0c00000c0c
def w99 : Nat := 0x3c3c00003c3c00003c3c00003c3c
def w100 : Nat := 0x8888000088880000888800008888
def w101 : Nat := 0xc0c00000c0c00000c0c00000c0c0
def w102 : Nat := 0xecec0000ecec0000ecec0000ecec
def w103 : Nat := 0xeeec0000eeec0000eeec0000eeec
def w104 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w105 : Nat := 0xff880000ff880000ff880000ff88
def w106 : Nat := 0xffec0000ffec0000ffec0000ffec
def w107 : Nat := 0xfffc0000fffc0000fffc0000fffc
def w108 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w109 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def w110 : Nat := 0xf000f000f000f000f000f000f000f0
def w111 : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def w112 : Nat := 0x8080808080808080808080808080808
def w113 : Nat := 0x80808aa080808aa080808aa080808aa
def w114 : Nat := 0xa0a0a080a0a0a080a0a0a080a0a0a08
def w115 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w116 : Nat := 0xc0c0cae0c0c0cae0c0c0cae0c0c0cae
def w117 : Nat := 0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c
def w118 : Nat := 0xf0caf8c0f0caf8c0f0caf8c0f0caf8c
def w119 : Nat := 0xf0f0f080f0f0f080f0f0f080f0f0f08
def w120 : Nat := 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w121 : Nat := 0x28282828282828282828282828282828
def w122 : Nat := 0x2a2a2a002a2a2a002a2a2a002a2a2a00
def w123 : Nat := 0x2a2a2aaa2a2a2aaa2a2a2aaa2a2a2aaa
def w124 : Nat := 0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w125 : Nat := 0x2f2f2f002f2f2f002f2f2f002f2f2f00
def w126 : Nat := 0x3c3c3c003c3c3c003c3c3c003c3c3c00
def w127 : Nat := 0x4444444c4444444c4444444c4444444c
def w128 : Nat := 0x545454fc545454fc545454fc545454fc
def w129 : Nat := 0x55445f4c55445f4c55445f4c55445f4c
def w130 : Nat := 0x5a5a5af05a5a5af05a5a5af05a5a5af0
def w131 : Nat := 0x5a5a78785a5a78785a5a78785a5a7878
def w132 : Nat := 0x5f5f5f4c5f5f5f4c5f5f5f4c5f5f5f4c
def w133 : Nat := 0x7f7f7f007f7f7f007f7f7f007f7f7f00
def w134 : Nat := 0x808080aa808080aa808080aa808080aa
def w135 : Nat := 0x82828282828282828282828282828282
def w136 : Nat := 0x88888880888888808888888088888880
def w137 : Nat := 0x8888a8a88888a8a88888a8a88888a8a8
def w138 : Nat := 0x8888f8f88888f8f88888f8f88888f8f8
def w139 : Nat := 0x8a8a8a008a8a8a008a8a8a008a8a8a00
def w140 : Nat := 0x8f808f808f808f808f808f808f808f80
def w141 : Nat := 0x8f8f8f008f8f8f008f8f8f008f8f8f00
def w142 : Nat := 0x8f8f8f808f8f8f808f8f8f808f8f8f80
def w143 : Nat := 0x8f8f8f888f8f8f888f8f8f888f8f8f88
def w144 : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa80
def w145 : Nat := 0xaeaeae0caeaeae0caeaeae0caeaeae0c
def w146 : Nat := 0xbbb8bbb8bbb8bbb8bbb8bbb8bbb8bbb8
def w147 : Nat := 0xbbbbbb88bbbbbb88bbbbbb88bbbbbb88
def w148 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c000
def w149 : Nat := 0xc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cc
def w150 : Nat := 0xc0c0c0eac0c0c0eac0c0c0eac0c0c0ea
def w151 : Nat := 0xc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0
def w152 : Nat := 0xc3c3c300c3c3c300c3c3c300c3c3c300
def w153 : Nat := 0xc8c8c8c0c8c8c8c0c8c8c8c0c8c8c8c0
def w154 : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w155 : Nat := 0xccccccc0ccccccc0ccccccc0ccccccc0
def w156 : Nat := 0xcccceeeecccceeeecccceeeecccceeee
def w157 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w158 : Nat := 0xcececececececececececececececece
def w159 : Nat := 0xcfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc0
def w160 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w161 : Nat := 0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w162 : Nat := 0xdddddd00dddddd00dddddd00dddddd00
def w163 : Nat := 0xe8e8e8c0e8e8e8c0e8e8e8c0e8e8e8c0
def w164 : Nat := 0xecececccecececccecececccecececcc
def w165 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w166 : Nat := 0xf050f050f050f050f050f050f050f050
def w167 : Nat := 0xf8f8f8f0f8f8f8f0f8f8f8f0f8f8f8f0
def w168 : Nat := 0xfafafaf0fafafaf0fafafaf0fafafaf0
def w169 : Nat := 0xfafafaf8fafafaf8fafafaf8fafafaf8
def w170 : Nat := 0xfcfcfcc0fcfcfcc0fcfcfcc0fcfcfcc0
def w171 : Nat := 0xfefefefefefefefefefefefefefefefe
def w172 : Nat := 0xff00fff0ff00fff0ff00fff0ff00fff0
def w173 : Nat := 0xff0aff0aff0aff0aff0aff0aff0aff0a
def w174 : Nat := 0xff0cff0cff0cff0cff0cff0cff0cff0c
def w175 : Nat := 0xff3cff3cff3cff3cff3cff3cff3cff3c
def w176 : Nat := 0xff70ff70ff70ff70ff70ff70ff70ff70
def w177 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w178 : Nat := 0xfff8fff8fff8fff8fff8fff8fff8fff8
def w179 : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def w180 : Nat := 0xffff8080ffff8080ffff8080ffff8080
def w181 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w182 : Nat := 0xffffaa88ffffaa88ffffaa88ffffaa88
def w183 : Nat := 0xffffff88ffffff88ffffff88ffffff88
def w184 : Nat := 0xfffffff0fffffff0fffffff0fffffff0
def w185 : Nat := 0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by intro s hs; cases hs
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(3,1),(3,2),(5,1),(5,4),(6,2),(6,4)],[],[])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s1_D3 : List StD := [
([w1,w3,w4],[[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s1_D2 : List StD := []
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C3x0 : levelOK true s1_T s1_t 2 (s1_D2.map Prod.fst) ((s1_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep s1_B s1_W s1_I2 (chunks 32 s1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C3x0
  ))
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0xe880e880e880e880e880e880e880e880
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S1 : SliceN true s2_R s2_T (0xf0f0000000000000f0f0,4,[0,1,3]) := mkSlice (w:=4) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S2 : SliceN true s2_R s2_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S3 : SliceN true s2_R s2_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2]),(0xf0f0000000000000f0f0,4,[0,1,3]),(0xcccc000000000000cccc,4,[0,2,3]),(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,s2_S1,s2_S2,s2_S3,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(14,6),(14,12),(14,10),(13,12),(11,3),(7,3),(7,5),(11,10),(13,5),(13,9),(7,6),(11,9)],[],[[1,2,0,1],[2],[0],[0,1],[0,2],[0,2,1],[1],[1,2,0,1,0],[2,1],[2,1,0]])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s2_D6 : List StD := [
([w1,w3,w4,w0],[[1,3,500,6,502],[5006,2,7,501,5,502],[5008,0,10,503,4,502],[5003,9,11,501,2,500],[5005,8,6,503,0,500],[5000,4,5,503,0,501]])]
noncomputable def s2_D5 : List StD := [
([w7,w1,w3,w4,w0],[[500],[502],[2,5,501,5000],[0,5001,4,503,5007],[500,502],[2,5,3,502],[0,5001,4,3,502],[9,5002,2,1,500],[8,5004,0,1,500],[4,5,0,2]])]
noncomputable def s2_D4 : List StD := [
([w38,w1,w3,w4,w0],[[10],[6],[5],[0,503,5009],[1,7,3],[2,3,7],[0,3,4],[9,1,2],[8,1,0],[4,2,0]]),
([w115,w1,w3,w4,w0],[[7],[1,6],[2,5],[0,4],[1,6],[2,3,5],[0,3,4],[11,1],[6,1],[5,2]]),
([w7,w10,w3,w4,w0],[[3,501,7],[6],[2,501,7],[0,7,4],[1,500,3],[5],[0,3,8],[1,2],[8,1,0],[4,2,0]])]
noncomputable def s2_D3 : List StD := [
([w124,w3,w4,w0],[[1,6],[2,3,7],[0,3,10],[9,1,2],[6,1],[5,2]]),
([w7,w10,w5,w0],[[3,501,7],[1,501,6],[0,7,4],[1,500,3],[0,3,8],[4,1,0]])]
def s2_D2 : List StD := []
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C3x0 : levelOK true s2_T s2_t 2 (s2_D2.map Prod.fst) ((s2_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep s2_B s2_W s2_I2 (chunks 32 s2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C4x0 : levelOK true s2_T s2_t 3 (s2_D3.map Prod.fst) ((s2_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I4 : LevelN true s2_T 4 s2_D4 := levelStep s2_B s2_W s2_I3 (chunks 32 s2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C5x0 : levelOK true s2_T s2_t 4 (s2_D4.map Prod.fst) ((s2_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I5 : LevelN true s2_T 5 s2_D5 := levelStep s2_B s2_W s2_I4 (chunks 32 s2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C6x0 : levelOK true s2_T s2_t 5 (s2_D5.map Prod.fst) ((s2_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I6 : LevelN true s2_T 6 s2_D6 := levelStep s2_B s2_W s2_I5 (chunks 32 s2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C6x0
  ))
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_I6 (by decide +kernel)
def s3_T : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s3_B s1_B s1_L (by decide +kernel)
theorem s3_S1 : SliceN true s3_R s3_T (0xf0f0000000000000f0f,4,[0,1,3]) := mkSlice (w:=0) s3_B s1_B s1_L (by decide +kernel)
theorem s3_S2 : SliceN true s3_R s3_T (0x33330000000000003333,4,[0,2,3]) := mkSlice (w:=0) s3_B s1_B s1_L (by decide +kernel)
theorem s3_S3 : SliceN true s3_R s3_T (0x55550000000000005555,4,[1,2,3]) := mkSlice (w:=0) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2]),(0xf0f0000000000000f0f,4,[0,1,3]),(0x33330000000000003333,4,[0,2,3]),(0x55550000000000005555,4,[1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,s3_S1,s3_S2,s3_S3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[(6,2),(10,2),(3,2),(5,1),(3,1),(6,4),(9,1),(9,8),(12,4),(12,8),(10,8),(5,4)],[],[[2],[0,1],[0,1,2],[0,1,2,1],[0,2,1],[1],[1,0],[1,2],[1,2,0,1],[1,2,1],[2,1]])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s3_D6 : List StD := [
([w1,w3,w4,w0],[[500,5,4,2,501],[503,0,5005,3,11,501],[502,1,5010,6,7,501],[503,3,5001,0,5,500],[502,6,5004,1,10,500],[502,1,5008,8,9,503]])]
noncomputable def s3_D5 : List StD := [
([w1,w3,w165,w4,w0],[[500,501],[500],[0,2,3,5002,501],[1,2,6,5003,501],[500,501],[3,4,0,5007,500],[6,4,1,5009,500],[9,503,0,5000],[8,502,1,5000],[1,0,8,9]])]
noncomputable def s3_D4 : List StD := [
([w1,w3,w4,w177,w16],[[7,5006,10],[0,3],[2],[501,6],[3,0],[500,1],[5],[0,3],[3,0],[500,1]]),
([w1,w3,w4,w171,w0],[[5,4],[2,3,0],[7],[2,6,1],[4,5],[10],[5,1,6],[9],[0,8,1],[502,1]]),
([w109,w1,w3,w4,w0],[[7,2],[10,4],[9,0],[1],[7,4,2],[2,3,0],[2,7],[4,0,3],[4,10],[0,8,9]])]
noncomputable def s3_D3 : List StD := [
([w1,w9,w16,w21],[[7,2],[5,2,11],[2,11],[502,5,4],[502,0,3],[503,5]]),
([w111,w1,w3,w4],[[1,2,6],[6,5,1],[1,0,8],[5,4],[2,3,0],[4,5]])]
def s3_D2 : List StD := []
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C3x0 : levelOK true s3_T s3_t 2 (s3_D2.map Prod.fst) ((s3_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep s3_B s3_W s3_I2 (chunks 32 s3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C4x0 : levelOK true s3_T s3_t 3 (s3_D3.map Prod.fst) ((s3_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep s3_B s3_W s3_I3 (chunks 32 s3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C5x0 : levelOK true s3_T s3_t 4 (s3_D4.map Prod.fst) ((s3_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I5 : LevelN true s3_T 5 s3_D5 := levelStep s3_B s3_W s3_I4 (chunks 32 s3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C6x0 : levelOK true s3_T s3_t 5 (s3_D5.map Prod.fst) ((s3_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I6 : LevelN true s3_T 6 s3_D6 := levelStep s3_B s3_W s3_I5 (chunks 32 s3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C6x0
  ))
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_I6 (by decide +kernel)
def s4_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[(6,2),(6,4),(3,1),(3,2),(5,1),(5,4),(9,1)],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s4_D4 : List StD := [
([w1,w3,w4,w0],[[1,5,2,3],[0,3,4,5],[500],[4,2,0,1],[6,1,500],[6,0,500]])]
def s4_D3 : List StD := []
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C4x0 : levelOK true s4_T s4_t 3 (s4_D3.map Prod.fst) ((s4_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep s4_B s4_W s4_I3 (chunks 32 s4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C4x0
  ))
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_I4 (by decide +kernel)
def s5_T : Nat := 0xa880a880a880a880a880a880a880a880
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(7,3),(7,5),(11,3),(11,9),(13,5),(13,9)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s5_D4 : List StD := [
([w1,w3,w4,w0],[[500],[500],[500],[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s5_D3 : List StD := []
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C4x0 : levelOK true s5_T s5_t 3 (s5_D3.map Prod.fst) ((s5_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep s5_B s5_W s5_I3 (chunks 32 s5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C4x0
  ))
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_I4 (by decide +kernel)
def s6_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_S0 : SliceN true s6_R s6_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_S0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(5,4),(6,2),(6,4),(10,2),(3,1),(3,2),(5,1),(9,1),(9,8),(10,8)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s6_D4 : List StD := [
([w1,w3,w4,w0],[[2,0,4,5],[1,5,6,0],[3,0,7,8],[6,4,1,2],[7,2,3,9],[3,1,500]])]
def s6_D3 : List StD := []
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s6_C4x0 : levelOK true s6_T s6_t 3 (s6_D3.map Prod.fst) ((s6_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep s6_B s6_W s6_I3 (chunks 32 s6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C4x0
  ))
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_I4 (by decide +kernel)
def s7_T : Nat := 0xeae8e880eae8e880eae8e880eae8e880
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xffff000000000000ffff,7,[0,1,2,3]) := mkSlice (w:=0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S1 : SliceN true s7_R s7_T (0xff00ff0000000000ff00ff,7,[0,1,2,4]) := mkSlice (w:=0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S2 : SliceN true s7_R s7_T (0xaaaaaaaa00000000aaaaaaaa,7,[1,2,3,4]) := mkSlice (w:=1) s7_B s3_B s3_L (by decide +kernel)
theorem s7_S3 : SliceN true s7_R s7_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s7_B s4_B s4_L (by decide +kernel)
theorem s7_S4 : SliceN true s7_R s7_T (0xff00ff0000000000ff00ff00,5,[0,1,2,4]) := mkSlice (w:=8) s7_B s4_B s4_L (by decide +kernel)
theorem s7_S5 : SliceN true s7_R s7_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S6 : SliceN true s7_R s7_T (0xf0f0f0f000000000f0f0f0f0,5,[0,1,3,4]) := mkSlice (w:=4) s7_B s6_B s6_L (by decide +kernel)
theorem s7_S7 : SliceN true s7_R s7_T (0x333333330000000033333333,5,[0,2,3,4]) := mkSlice (w:=0) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S8 : SliceN true s7_R s7_T (0xcccccccc00000000cccccccc,5,[0,2,3,4]) := mkSlice (w:=2) s7_B s6_B s6_L (by decide +kernel)
theorem s7_S9 : SliceN true s7_R s7_T (0xff00000000000000ff0000,4,[0,1,2]) := mkSlice (w:=16) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S10 : SliceN true s7_R s7_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S11 : SliceN true s7_R s7_T (0xf0f0000000000000f0f0,4,[0,1,3]) := mkSlice (w:=4) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S12 : SliceN true s7_R s7_T (0xf000f00000000000f000f0,4,[0,1,4]) := mkSlice (w:=4) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S13 : SliceN true s7_R s7_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S14 : SliceN true s7_R s7_T (0xcc00cc0000000000cc00cc,4,[0,2,4]) := mkSlice (w:=2) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S15 : SliceN true s7_R s7_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S16 : SliceN true s7_R s7_T (0xaa00aa0000000000aa00aa,4,[1,2,4]) := mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S17 : SliceN true s7_R s7_T (0xa0a0a0a000000000a0a0a0a,4,[1,3,4]) := mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel)
theorem s7_S18 : SliceN true s7_R s7_T (0x222222220000000022222222,4,[2,3,4]) := mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(0xffff000000000000ffff,7,[0,1,2,3]),(0xff00ff0000000000ff00ff,7,[0,1,2,4]),(0xaaaaaaaa00000000aaaaaaaa,7,[1,2,3,4]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]),(0xf0f0f0f000000000f0f0f0f0,5,[0,1,3,4]),(0x333333330000000033333333,5,[0,2,3,4]),(0xcccccccc00000000cccccccc,5,[0,2,3,4]),(0xff00000000000000ff0000,4,[0,1,2]),(0xff00000000000000ff00,4,[0,1,2]),(0xf0f0000000000000f0f0,4,[0,1,3]),(0xf000f00000000000f000f0,4,[0,1,4]),(0xcccc000000000000cccc,4,[0,2,3]),(0xcc00cc0000000000cc00cc,4,[0,2,4]),(0xaaaa000000000000aaaa,4,[1,2,3]),(0xaa00aa0000000000aa00aa,4,[1,2,4]),(0xa0a0a0a000000000a0a0a0a,4,[1,3,4]),(0x222222220000000022222222,4,[2,3,4])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,s7_S1,s7_S2,s7_S3,s7_S4,s7_S5,s7_S6,s7_S7,s7_S8,s7_S9,s7_S10,s7_S11,s7_S12,s7_S13,s7_S14,s7_S15,s7_S16,s7_S17,s7_S18,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(3,[]),(7,[]),(5,[]),(4,[]),(8,[]),(11,[]),(17,[]),(0,[]),(18,[]),(13,[]),(12,[]),(1,[(0,0,1)]),(1,[(0,1,2)]),(9,[]),(2,[(0,0,1)]),(1,[]),(2,[]),(10,[]),(0,[(1,1,3)]),(2,[(1,0,1)]),(0,[(0,1,2)]),(2,[(1,0,2)]),(1,[(2,0,3)]),(0,[(0,0,1)]),(0,[(2,1,2)]),(2,[(1,2,3)]),(0,[(1,1,2)]),(14,[]),(2,[(2,0,1)]),(0,[(0,1,2),(1,1,2)]),(1,[(2,1,2)]),(2,[(0,0,1),(1,0,1)]),(0,[(1,1,3),(0,0,4)]),(1,[(2,1,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,0,2)]),(2,[(3,1,0)]),(0,[(0,0,3)]),(0,[(2,0,2)]),(2,[(2,0,3)]),(1,[(1,1,2)]),(6,[(1,2,3)]),(0,[(0,1,3)]),(0,[(3,2,3)]),(1,[(1,1,2),(0,0,4)]),(1,[(3,2,1)]),(0,[(0,1,2),(1,1,2),(3,4,5)]),(0,[(2,1,3)]),(1,[(0,0,2),(3,4,1)]),(1,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,0,3)]),(2,[(0,0,1),(1,0,1),(3,4,5)]),(1,[(0,1,3)]),(2,[(2,1,0)]),(0,[(0,0,2)]),(1,[(1,1,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(0,1,4)]),(2,[(1,1,0)]),(2,[(2,1,2)]),(3,[(1,1,3)]),(0,[(1,0,3)]),(1,[(0,1,2),(1,1,2),(0,0,5)]),(2,[(1,1,2)]),(2,[(1,2,3),(3,1,4)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,1,2),(1,4,3)]),(0,[(1,2,3)]),(0,[(2,0,3)]),(1,[(0,0,2)]),(1,[(0,0,2),(3,2,1)]),(1,[(1,1,2),(2,4,3)]),(1,[(3,0,1)]),(1,[(3,2,3)]),(2,[(1,0,2),(3,1,4)]),(8,[(1,2,3)]),(15,[]),(0,[(0,0,2),(3,2,1)]),(0,[(0,1,2),(1,1,2),(0,0,5)]),(0,[(2,1,2),(3,1,2)]),(2,[(0,0,1),(1,4,2)]),(2,[(1,1,0),(0,0,1)]),(7,[(2,0,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,1,2),(1,1,2),(0,5,3)]),(0,[(1,0,1)]),(0,[(1,2,1)]),(1,[(0,1,2),(0,0,4)]),(1,[(2,1,2),(3,1,2)]),(2,[(0,1,0)]),(2,[(3,0,1)]),(5,[(2,0,3)]),(0,[(0,0,1),(0,1,2)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,2),(3,4,3)]),(0,[(1,1,2),(0,4,3)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(3,4,1)]),(0,[(2,2,1),(3,4,0)]),(0,[(2,2,3)]),(0,[(3,1,3)]),(1,[(0,1,2),(1,1,2),(0,5,3)]),(1,[(1,1,3),(0,0,4)]),(1,[(1,2,3),(0,1,4)]),(1,[(3,2,0)]),(2,[(0,0,1),(1,2,3)]),(2,[(2,0,1),(3,0,1)]),(4,[(2,0,3)]),(0,[(0,0,1),(2,4,2)]),(0,[(0,0,2),(3,4,0)]),(0,[(0,1,2),(3,4,1)]),(0,[(0,2,3)]),(0,[(1,1,2),(1,4,3)]),(0,[(1,1,2),(1,4,3),(0,0,5)]),(0,[(1,1,2),(2,1,2)]),(0,[(2,0,2),(1,4,1)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,0,2),(2,4,1)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,2,1),(3,4,3)]),(0,[(2,2,3),(3,4,0)]),(0,[(2,2,3),(3,4,1)]),(0,[(3,1,2)]),(1,[(0,0,1),(0,1,2)]),(1,[(0,0,1),(0,4,2)]),(1,[(0,0,1),(2,4,3)]),(1,[(0,0,2),(1,4,1)]),(1,[(0,1,2),(2,0,4)]),(1,[(0,1,2),(2,4,3)]),(1,[(1,1,2),(0,4,3)]),(1,[(1,1,3),(2,1,3)]),(1,[(1,2,3)]),(1,[(2,0,2),(0,1,2)]),(1,[(2,0,2),(3,4,1)]),(1,[(2,0,3),(2,1,3)]),(1,[(2,2,1),(3,4,0)]),(2,[(0,0,1),(1,4,3)]),(2,[(2,3,0)]),(0,[(0,0,2),(1,4,1),(0,1,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(1,0,2)]),(0,[(1,1,3),(0,4,2)]),(0,[(2,0,2),(2,4,1),(0,1,2)]),(1,[(0,0,1),(0,4,2),(1,5,3)]),(1,[(0,0,1),(2,4,2)]),(1,[(0,0,2),(3,4,0)]),(1,[(0,0,2),(3,4,3)]),(1,[(0,1,2),(3,4,1)]),(1,[(1,1,2),(2,1,2)]),(1,[(1,1,3),(0,1,3)]),(1,[(2,0,2),(1,4,1)]),(1,[(2,0,2),(2,1,2)]),(1,[(2,0,2),(2,4,1)]),(1,[(2,0,2),(2,4,3)]),(1,[(2,0,3),(1,4,1)]),(1,[(2,1,2),(0,2,3)]),(1,[(2,1,2),(2,4,3)]),(1,[(2,2,3),(1,4,1)]),(1,[(3,0,2),(0,0,1)]),(1,[(3,1,2)]),(1,[(3,1,2),(0,0,1)]),(2,[(0,2,0)]),(2,[(1,0,1),(1,4,2)]),(2,[(1,0,2),(1,2,3)]),(2,[(1,0,2),(1,4,3)]),(2,[(1,1,3)]),(2,[(1,1,3),(3,0,4)]),(2,[(1,2,3),(3,0,4)]),(2,[(1,3,2)]),(2,[(2,0,2)]),(2,[(2,1,3),(1,4,0)]),(2,[(2,3,2)]),(4,[(1,2,3)]),(5,[(0,0,1)]),(0,[(0,0,1),(1,2,3)]),(0,[(0,0,3),(0,1,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(3,1,3),(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(0,0,2),(1,4,1),(0,1,2)]),(1,[(1,1,3),(3,2,4)]),(1,[(2,0,2),(2,4,1),(0,1,2)]),(1,[(2,0,3),(0,1,2)]),(1,[(2,0,3),(0,1,2),(1,1,2)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(2,1,2)]),(1,[(2,2,1),(3,4,3)]),(2,[(0,0,1),(1,4,2),(1,0,1)]),(2,[(1,1,2),(0,0,4)]),(2,[(1,2,3),(0,0,4)]),(2,[(3,0,1),(1,1,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(0,0,1),(0,4,2),(3,5,3)]),(0,[(0,0,1),(1,2,3),(0,0,5)]),(0,[(0,0,2),(3,2,3)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,2,1),(3,2,3)]),(0,[(1,2,1),(0,0,4)]),(0,[(2,0,2),(1,1,3)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,3)]),(0,[(3,0,3),(0,0,1)]),(0,[(3,1,3),(0,0,1)]),(0,[(3,1,3),(3,4,0)]),(0,[(3,2,3),(0,1,2)]),(1,[(0,0,1),(1,2,3)]),(1,[(0,0,1),(1,4,2)]),(1,[(0,0,1),(1,4,3)]),(1,[(0,0,1),(3,4,2)]),(1,[(0,0,2),(2,1,3)]),(1,[(0,1,2),(1,4,3)]),(1,[(0,1,2),(1,4,3),(1,1,2)]),(1,[(0,1,2),(3,4,3)]),(2,[(0,0,1),(3,4,0)]),(2,[(1,0,1),(1,0,2)]),(2,[(1,0,1),(1,2,3)]),(2,[(1,0,1),(2,0,1)]),(2,[(1,0,3),(0,1,4)]),(2,[(1,2,3),(0,1,4)]),(2,[(2,0,1),(1,0,2)]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,1),(1,4,2)]),(2,[(2,0,3),(1,4,2)]),(2,[(2,1,2),(3,4,0)]),(7,[(0,0,1)]),(7,[(2,0,1)]),(16,[]),(0,[(0,0,1),(0,0,3),(0,1,3)]),(0,[(0,0,1),(0,1,3)]),(0,[(0,0,1),(0,4,3)]),(0,[(0,0,1),(1,1,2)]),(0,[(0,0,1),(1,1,3)]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(3,2,3)]),(0,[(0,0,2),(0,4,3),(3,5,1)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(1,1,3),(3,2,5)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(0,1,3),(0,2,3)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,2),(0,4,3),(2,0,5)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,2),(1,4,3),(0,0,5)]),(0,[(0,1,2),(1,4,3),(1,1,2)]),(0,[(0,1,3),(3,2,3)]),(0,[(0,2,3),(0,0,2)]),(0,[(0,2,3),(0,1,2)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(3,4,1)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,3),(0,0,3)]),(0,[(1,1,2),(0,1,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,0,2),(0,2,3)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(0,0,3)]),(0,[(2,1,2),(1,1,3)]),(0,[(2,1,3),(0,0,3)]),(0,[(3,0,1)]),(0,[(3,0,1),(0,0,2)]),(0,[(3,0,2)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,1,2),(3,4,0)]),(0,[(3,2,3),(2,0,2)]),(0,[(3,2,3),(2,1,2)]),(0,[(3,2,3),(3,4,1)]),(1,[(0,0,1),(0,0,3)]),(1,[(0,0,1),(1,1,2)]),(1,[(0,0,1),(1,2,3),(0,0,5)]),(1,[(0,0,1),(1,4,2),(0,0,2)]),(1,[(0,0,1),(1,4,3),(0,0,3)]),(1,[(0,0,1),(2,2,3)]),(1,[(0,0,1),(3,2,3)]),(1,[(0,0,1),(3,2,4)]),(1,[(0,0,2),(3,2,3)]),(1,[(0,1,2),(0,0,2)]),(1,[(0,1,2),(1,4,3),(1,1,2),(0,6,3)]),(1,[(0,1,3),(0,2,3)]),(1,[(0,1,3),(3,2,3)]),(1,[(0,2,1),(3,2,3)]),(1,[(1,0,3)]),(1,[(1,0,3),(0,0,3)]),(1,[(1,1,2),(0,1,2)]),(1,[(1,1,3),(3,2,0)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,0,1)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,3),(0,1,2),(1,1,2),(0,6,3)]),(1,[(2,0,3),(1,1,2),(0,5,3)]),(1,[(2,1,2),(0,0,3)]),(1,[(2,1,2),(2,0,2)]),(1,[(2,1,3),(0,0,3)]),(1,[(3,0,1),(0,0,2)]),(1,[(3,1,3),(3,4,0)]),(2,[(0,0,1),(1,0,2)]),(2,[(0,0,1),(2,4,3)]),(2,[(0,0,2)]),(2,[(1,0,1),(0,0,1)]),(2,[(1,0,1),(1,1,2)]),(2,[(1,0,1),(2,4,3)]),(2,[(1,0,2),(0,1,4)]),(2,[(1,0,2),(1,1,3)]),(2,[(1,0,2),(1,4,3),(3,1,5)]),(2,[(1,0,2),(2,4,3)]),(2,[(1,0,3),(1,3,2)]),(2,[(1,0,3),(2,0,3)]),(2,[(1,0,3),(2,1,2)]),(2,[(1,1,0),(1,1,2)]),(2,[(1,1,2),(2,0,3)]),(2,[(1,1,3),(3,4,0)]),(2,[(1,2,3),(3,4,0)]),(2,[(2,0,1),(2,0,3)]),(2,[(2,0,1),(2,4,3)]),(2,[(2,0,3),(2,1,2)]),(2,[(3,0,1),(1,1,3)]),(2,[(3,0,2)]),(2,[(3,1,0),(1,0,2)]),(4,[(0,0,3)]),(4,[(1,1,3)]),(6,[(1,1,2),(1,2,3)]),(7,[(0,0,2)]),(8,[(1,1,3),(1,2,3)]),(8,[(1,3,2)]),(8,[(2,0,3),(1,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(22,6),(14,6),(14,12),(13,12),(14,10),(7,6),(25,9),(13,9),(21,5),(11,9),(25,17),(13,5),(11,10),(21,17),(19,17),(19,18),(11,3),(19,3),(7,3),(25,24),(22,20),(7,5),(22,18),(21,20),(7,1),(25,26),(30,28),(14,8),(25,28),(7,2),(22,16),(22,26),(19,1),(30,26),(14,26),(19,2),(22,28),(7,4),(14,28),(21,28),(11,26),(13,8),(14,3),(14,9),(19,26),(7,9),(7,12),(7,17),(7,20),(11,8),(13,1),(13,28),(19,10),(19,20),(19,24),(21,3),(22,3),(25,3)],[],[[1],[3],[1,3]])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s7_D9 : List StD := [
([w1,w3,w4,w0,w2],[[2,3,517,5,5000],[5000,4,12,517,3],[516,1,517,3,5001,5],[508,0,517,15,3],[7,9,4,2,5000],[516,11,1,2,5001],[508,8,5001,0,14],[516,16,5000,1,4,5002],[508,17,5002,0,13,5000],[508,0,6,10,516]])]
noncomputable def s7_D8 : List StD := [
([w7,w1,w3,w4,w0,w2],[[517,5000,5],[517],[502,4,18,5000],[512,1,16,502,5001],[524,0,5001,17,502],[517,5000,2],[517,19,3],[512,1,517,3],[524,0,517,19],[502,7,4,2,5000],[512,11,1,2,502],[524,8,5001,0,20,502],[512,16,1,4,5002],[524,17,5001,0,13,5000],[524,0,6,10,512]]),
([w14,w1,w3,w4,w0,w2],[[517,12],[500,2,507,9],[517],[536,1,511,16,5001],[539,0,506,17,5001],[517,3,5],[517,4],[536,1,517,3],[539,0,517,23],[507,9,500,4,2],[536,11,1,2,5001],[539,8,5001,0,14],[536,16,500,4,511,1],[539,17,500,22,506,4],[539,0,6,10,536]]),
([w13,w1,w3,w4,w0,w2],[[508],[501,2,579,9,5000,5001],[501,5000,4,579,7,5002],[523,1,514,11],[508,517],[517,19,15],[517,15,23],[523,1,517,19],[508,517],[7,9,4,2,5000],[523,11,1,2],[508,0,14],[523,16,5000,1,4],[508,0,5000,13],[508,10,0]]),
([w1,w5,w3,w4,w0,w2],[[503,3,515,5,507],[502,3,515,5,509,5000],[503,5000,12,515,3,507],[513,1,515,3,5001,5],[521,0,515,15,3],[502,2],[503,5000,4],[513,11,1,503,5001],[521,8,5001,0,503],[5000,502,7,503,9],[513,11,1,9,502],[521,8,5001,0,14,502],[513,16,5000,1,7,503],[521,17,5002,0,13,503],[521,0,6,10,513]]),
([w1,w3,w4,w9,w0,w2],[[2,3,520,5,505],[5000,4,12,520,3,500],[19,520,3,500],[541,1,520,3,5001,5],[527,0,520,15,3],[5000,500,2,505,4],[505,5000,9],[541,11,505,2,528,1],[527,8,505,20,510,2],[500,7],[541,16,500,4,511,1],[527,17,500,22,506,4],[541,10,500,1,511,5001],[527,6,500,5001,0,506],[527,0,6,10,541]]),
([w11,w1,w3,w4,w0,w2],[[500,3,529,12,509,5000],[502,9],[500,4],[531,1,511,16,5001],[525,0,506,17,5001],[502,2,529,5,509,3],[12,529,3,500],[531,1,529,3,5001,5],[525,0,529,15,3],[502,7,500,2,5000,24],[531,11,1,2,502],[525,8,5001,0,20,502],[531,16,500,7,511,1],[525,17,500,13,506,0],[525,0,6,10,531]]),
([w1,w3,w4,w0,w16,w2],[[2,3,522,5,505],[5000,4,12,522,3],[516,16,1],[23,522,3,504,5002],[519,0,522,15,3],[7,9,505,2],[516,5001,2],[516],[519,8,505,26,510,2],[516,1,16],[5000,13,504,4,5002],[519,17,0,13,5000],[516,5001,11],[519,0,516,5001,6],[519,8,504,0,518]]),
([w19,w1,w3,w4,w0,w2],[[501,3,540,5,510,5002],[508],[501,7,510,5000,4,5002],[534,11,514,1],[508,0],[502,20,540,5,510,3],[4,12,540,3],[534,1,540,3,5001,5],[508,8,15],[502,14,510,20],[534,11,510,26,502,1],[508,14],[534,16,1,4],[508,8,6],[508,6,8]]),
([w1,w3,w4,w0,w2,w6],[[2,3,526,5,5000],[5000,4,12,526,3],[516,10,5001,3],[508,6,15],[5,526,3,501],[7,9,4,2,5000],[516,5001,2,10],[508,14,6],[21,501,2,5000],[516,5002,4,10],[508,5000,13,6],[5000,18,501,4],[508,516],[508],[508,516]])]
noncomputable def s7_D7 : List StD := [
([w14,w10,w3,w4,w0,w2],[[517],[500,12,19],[517],[652,1,500,12,15],[613,0,500,15,12],[503,5,3],[517],[652,1,503,3,5],[613,0,503,23,3],[503,4,500],[652,11,511,1],[613,8,506,0],[652,16,503,4,1],[613,17,503,22,4],[613,0,506,6]]),
([w38,w1,w3,w4,w0,w2],[[515,503,5],[503,529],[503,18],[631,1,503,504,5001,516],[597,0,503,501,508],[515,3,12],[515,12,3],[631,1,515,3],[597,0,515,15],[515,503,4,7],[631,11,502,2,1],[597,8,502,14,2],[631,16,503,4,1],[597,17,503,13,4],[597,0,6,10,631]]),
([w7,w1,w3,w4,w50,w0,w2],[[502,520,5],[520],[502,507,18],[594,507],[1,713,16,5000,502],[0,739,17,5002,502],[520,502,2],[520,19,3],[520,19,3],[1,23,11,3],[0,3,8,19],[502,2,507,18],[517,520,594,507],[11,20,1,2],[8,2,0,20],[529,502],[16,18,1,5002],[17,18,0,5001,5000],[10,512,1,5002],[6,524,0,5001,5000],[0,1,6,10]]),
([w1,w3,w49,w4,w0,w2],[[561,19,5],[561,19,5],[561,12,5],[633,1,561,12],[586,0,561,15],[503],[503,505,21],[633,11,505,528],[586,8,505,510],[561,505,525],[633,10,505,504],[586,6,505,501],[633,16,528,1],[586,17,510,0],[586,0,510,6]]),
([w112,w1,w3,w4,w0,w2],[[529,500,12],[500,515],[500,18],[651,1,500,504,16],[612,0,500,501,17],[529,3,5],[529,19,3],[651,1,529,3],[612,0,529,19],[500,7,4],[651,11,502,2,1],[612,8,502,20,2],[651,16,500,4],[612,17,500,13],[612,0,506,6]]),
([w17,w10,w1,w3,w4,w0,w2],[[509,520],[19,537,12],[503],[537,4,520],[11,572,1,5000,509],[8,555,0,5002,509],[503,537,3],[503,509,21],[537],[1,549,11,503],[0,587,8,5001,503],[537,19,12],[537,503,4],[1,15,11,12],[0,12,8,15],[503,4,537],[11,21,1,509],[8,21,0,5001,509],[16,22,1,4],[17,4,0,22],[0,1,6,10]]),
([w17,w1,w3,w4,w0,w2],[[537,3,12],[503],[537,502,527],[549,11,502,504,1],[587,8,502,501,0],[537,3,12],[537,12,3],[549,1,537,3],[587,0,537,15],[503,7,502,21,4],[549,11,502,1],[587,8,502,5001,0],[549,16,1,4,503],[587,17,5001,0,13,503],[587,0,6,10,549]]),
([w7,w1,w3,w4,w0,w35,w2],[[502,522,12],[522],[4,502,5000,18],[512,502],[512],[0,568,17,502],[522,502,2],[4,19,7,3],[512,16,522,3],[512,522,3],[0,3,8,19],[7,502,2,5000,4],[512,16,502],[512,522],[8,2,0,20],[16,13,5001,4,512],[507,13,4],[17,4,0,13],[512,502],[0,16,6,5001,512],[0,524,17]]),
([w1,w3,w4,w0,w35,w2],[[512,522,12],[522,12,3],[512,16,522,3],[512,522,3],[568,0,522,19],[502,9,528,2],[512,16,504],[512,522],[568,8,518,0],[512,504],[504,503,13,500],[568,17,518,0],[512,504,1],[568,0,512,504],[568,0,504,501]]),
([w100,w1,w3,w4,w0,w2],[[540,501,5],[501,769],[501,500,18,503],[632,1,501,504,16],[524,501,17],[524,540,15],[540,15,3],[632,1,540,3],[524,8,0],[502,2,14],[632,11,502,2,1],[524,0,8],[632,16,514,1],[524,0,6],[524,6,0]]),
([w7,w1,w5,w4,w0,w2],[[515,502,5],[515,502,2],[515,502,500,5000,9],[630,1,502,9,14],[596,0,502,14,9],[515,3,502,2],[515,19,3],[630,1,515,3],[596,0,515,19],[680,502,594],[630,11,502,2,1],[596,8,502,20,2],[630,16,507,7,1],[596,17,507,13,0],[596,0,6,10,630]]),
([w7,w1,w3,w4,w9,w0,w2],[[502,520,5],[520],[4,503,18,520,500],[594,505],[1,778,16,528],[0,737,17,510],[520,502,2],[4,19,18,3],[520,19,3],[1,23,11,3],[0,3,8,19],[502,505],[594,505],[11,20,1,2],[8,2,0,20],[529,502],[16,18,1,4],[17,4,0,22],[10,512,1,505,528],[6,524,0,505,510],[0,1,6,10]]),
([w11,w10,w1,w3,w4,w0,w2],[[500,520],[19,537,12],[503],[500,4],[1,572,16,511],[0,555,17,506],[503,537,3],[2,503,505,21,537],[537],[1,573,11,511],[0,580,8,506],[2,19,21,12],[537,503,500],[1,15,11,12],[0,12,8,15],[503,500],[11,20,1,2],[8,2,0,20],[16,573,1,500,503],[17,580,0,500,503],[0,1,6,10]]),
([w11,w10,w1,w3,w0,w2],[[509,520],[537,19,12],[503],[573,1,511,16,4],[580,0,506,17,22],[537,500],[503,7,509,21,2],[573,1,11,7,503],[580,0,5001,8,13,503],[537,19,12],[573,1,537,12],[580,0,537,15],[573,11,509,2,1],[580,8,509,20,2],[580,0,6,10,573]]),
([w7,w1,w3,w4,w0,w16,w2],[[502,796],[522],[4,502,511,18,5000],[1,512,16],[827,575],[0,738,17,514],[522,502,2],[4,19,7,3],[1,23,16,3],[512,522,3],[0,3,8,19],[7,502,2,505],[512,502],[512],[8,2,0,26],[16,13,1,4],[507,13,505],[17,4,0,13],[512,502],[0,1,6,510],[8,524,0,505,510]]),
([w7,w1,w3,w4,w0,w21,w2],[[528],[566],[4,503,500,5000],[1,512,5001,504],[502,504,5000],[0,681,17,514],[566,528,2],[4,19,7,3],[1,23,11,3],[566,3],[0,3,8,19],[7,507,4,2],[11,20,1,2],[502,505,2,5000],[8,2,0,20],[512,507,4],[512],[17,4,0,33],[512,507],[0,1,6,5001,512],[17,524,0,5000]]),
([w19,w10,w1,w3,w4,w0,w2],[[501,503,510,5000,509],[15,540,12],[555],[22,503,4,500],[11,572,1,5000,509],[509,555,0],[506],[14,502,505,510,509],[540],[1,716,11,518],[6,555,8],[20,19,14,12],[540,506,4],[1,15,11,12],[555,8,540,15],[731,14,4,20],[11,14,1,26],[8,555,509,14],[16,22,1,4],[6,4,8,22],[8,1,6,10]]),
([w7,w1,w3,w4,w0,w2,w6],[[510],[526],[4,18,506,5000],[10,512,5001,504],[6,524,501],[502,501,5000],[526,510,2],[4,19,7,3],[512,10,526,3],[524,6,526,19],[526,3],[7,4,2,5000],[10,20,510,2],[6,2,528,20],[502,505,2,5000],[10,13,5001,4,512],[6,4,13,524],[507,18,4],[524,512],[524],[524,512]]),
([w1,w3,w158,w4,w0,w2],[[554,3,5],[554,3,5],[554,12,3],[657,1,554,3],[619,0,554,15],[500],[505,9,500,24],[657,11,505,9],[619,8,505,14],[505,521,517],[657,11,505,504],[619,8,505,501],[657,16,500,4,511,1],[619,17,500,22,506,4],[619,0,510,6]]),
([w65,w1,w3,w4,w0,w2],[[561,500,19],[500,594],[500,7],[659,1,500,504,10],[622,0,500,501,6],[561,3,5],[561,12,3],[659,1,561,3],[622,0,561,15],[500,505],[659,11,505,2],[622,8,505,20],[659,16,500,4],[622,17,500,22],[622,0,506,6]]),
([w1,w84,w3,w4,w0,w2],[[593,3,5],[593,3,5],[593,19,3],[640,1,593,3],[601,0,593,19],[500],[593,502,629],[640,11,502,504,1],[601,8,502,501,0],[593,500,4,7,502,9],[640,11,502,9,1],[601,8,502,14,0],[640,16,500,4,511,1],[601,17,500,13,506,4],[601,0,6,10,640]]),
([w1,w3,w4,w0,w173,w2],[[562,3,5],[562,12,3],[536,16,562,3],[536,562,3],[620,0,562,19],[511,7,4],[536,16,10],[504,502,20,505],[620,8,518,0],[536,504],[536,562],[620,17,500,22,518],[536,504,1],[620,0,536,10,16],[620,0,504,501]]),
([w97,w1,w3,w4,w0,w2],[[672,501,12],[501,505,9,502],[501,647],[660,1,501,504,16],[539,501,17],[672,3,5],[672,15,3],[660,1,672,3],[539,8,0],[500,13,4],[660,11,514,1],[539,0,8],[660,16,500,4],[539,0,501],[539,501]]),
([w14,w1,w5,w3,w0,w2],[[515,503],[507,18],[500,7,507,505],[639,1,511,16,7],[600,0,506,17,13],[515,3,5],[515,3,5],[639,1,515,3],[600,0,515,23],[500],[639,11,507,4,1],[600,8,507,22,4],[639,11,509,9,1],[600,8,509,14,0],[600,0,6,10,639]]),
([w14,w11,w1,w3,w0,w2],[[529,500,4],[529,500,12],[529,500,505,24,7],[658,1,500,7,16],[621,0,500,13,7],[529,3,500,4],[500,515],[658,1,500,4,16],[621,0,500,22,4],[529,3,5],[658,1,529,3],[621,0,529,23],[658,11,511,1],[621,8,506,0],[621,0,506,6]]),
([w14,w1,w3,w4,w0,w16,w2],[[511,572],[2,502,9,505],[522],[1,536,16],[500,511,504,5000,507],[0,705,17,514],[2,3,9,5],[4,511,522],[1,5,16,3],[522,23,3],[0,3,8,23],[509,9,4,2],[536,509,2],[536],[8,2,0,26],[16,22,1,4],[503,507,500,4,511],[17,4,0,22],[536,509],[0,1,6,5001,536],[8,539,0]]),
([w19,w14,w1,w3,w4,w0,w2],[[501,500,510,506],[3,540,5],[539],[22,503,4,500],[11,536,1,509],[509,539,0],[506,555],[20,502,14,505],[540],[1,798,16,518],[8,539,6],[20,3,14,5],[4,506,540],[1,5,11,3],[539,8,540,23],[732,14,4,20],[11,14,1,26],[8,539,509,14],[16,22,1,4],[6,4,8,22],[8,1,6,10]]),
([w14,w1,w3,w4,w0,w2,w6],[[506,555],[2,506,510,9],[526],[536,10,542,504],[539,6,542,501],[500,506,501,5000,507],[2,3,9,5],[4,506,526],[536,10,526,3],[539,6,526,23],[526,5,3],[9,4,2,506],[10,14,5001,2,536],[6,2,14,539],[509,21,2],[10,22,542,4],[6,4,542,22],[503,507,500,4,506],[539,536],[539],[539,536]]),
([w1,w3,w156,w4,w0,w2],[[644,19,5],[589,644],[644,12,5],[661,1,644,12],[589,17,0],[501],[505,9,21],[661,11,505,9],[589,0,505,32],[505,503,13,500],[661,10,505,504],[589,0,644],[661,16,528,1],[589,0,17],[589,528,10]]),
([w1,w85,w3,w4,w0,w2],[[575,668],[668,3,12],[668,12,3],[575,11,1],[623,0,668,19],[504],[502,500,4,503],[575,1,11],[623,8,502,501,0],[502,21,14],[575,1,11],[623,8,502,14,0],[575,1,10],[623,17,0,13,5000],[623,0,575,10,1]]),
([w1,w3,w4,w0,w34,w2],[[678,3,12],[678,12,3],[523,11,678,3],[564,523],[564,6,0],[7,9,4,2,5000],[523,16,11],[504,502,14,505],[564,0,6],[523,11,16],[504,503,13,500],[564,0,6],[523,501],[564,6,0],[564,6,0]]),
([w32,w1,w3,w4,w0,w2],[[675,501,5],[501,505,21,502],[501,500,18,503],[523,501,11],[571,501,8],[675,3,12],[675,12,3],[523,10,1],[571,6,0],[7,9,4,2,5000],[523,1,10],[571,0,6],[523,1,10],[571,0,6],[571,6,0]]),
([w13,w1,w5,w3,w4,w0,w2],[[521],[501,503,579,507],[14,502,9,505],[13,503,7,500],[1,689,11],[515],[515,15,507],[515,19,15],[515,15,23],[1,15,11,19],[0,521,515],[506],[510],[11,523,1,518],[521,0,595,501],[510,506,7,9],[11,14,1,9],[521,0,585,14],[16,13,1,7],[521,0,595,13],[0,1,10,521]]),
([w13,w1,w3,w4,w9,w0,w2],[[527],[2,502,21,505],[4,503,18,500],[501,506,579],[1,691,11],[520],[2,19,21,15],[4,15,18,23],[520,19,15],[1,15,11,19],[0,527,520],[510,506],[629,506],[11,20,1,2],[527,0,510,20],[525,506],[16,18,1,4],[527,0,506,22],[10,523,1,518],[527,0,506,501],[0,1,10,527]]),
([w13,w11,w1,w3,w4,w0,w2],[[501,500,579,506],[525],[2,502,21,505],[13,503,7,500],[1,692,11],[529],[19,529,15],[506,521],[506,4],[1,523,16,518],[0,525,506,501],[2,19,21,15],[529,15,23],[1,15,11,19],[0,525,529],[7,506,510,24],[11,20,1,2],[525,0,585,20],[16,13,1,7],[525,0,506,13],[0,1,10,525]]),
([w13,w1,w3,w4,w0,w16,w2],[[519],[2,502,9,505],[4,514,511,7,5002],[1,523,16],[501,514,504,518,579],[522],[2,19,9,15],[4,15,7,23],[1,15,16,19],[522,23,15],[0,519,522],[7,9,4,2],[523,518],[604,523],[519,0,514],[16,13,1,4],[507,13,518,506],[519,0,514],[548,518],[0,1,523,519],[519,0,514]]),
([w13,w108,w1,w3,w4,w0,w2],[[501,504,514,518,528],[548],[2,502,9,505],[4,514,511,7,5001],[10,523,11],[676],[19,676,15],[523],[4,518,506,18,507],[518,1],[548,0,611,501],[2,19,9,15],[4,15,7,23],[523,11,676,19],[0,548,676],[7,9,4,2],[11,523,518],[548,0,585,26],[10,13,11,4],[548,0,514],[0,11,523,10]]),
([w13,w19,w1,w3,w4,w0],[[540,501,0],[508],[540,501,505,32,8],[501,8,6],[641,1,501,6,11],[540,15,501,0],[508],[501,0,507,4],[641,11,501,514,1],[540,19,15],[540,15,23],[641,1,540,19],[585,14,510,20],[641,11,514,1],[641,16,514,1]]),
([w13,w1,w3,w4,w0,w6],[[508],[501,528,9,6],[501,511,7,6],[523,501,6],[523,526],[526,19,15],[526,15,23],[523,10,526,19],[526,501,0],[7,9,4,2,5000],[523,2,10],[501,509,21,0],[523,5000,4,10],[501,507,18,0],[508]]),
([w28,w1,w3,w4,w0,w2],[[515,503],[502,2,515],[503,4,515],[634,1,507,504],[557,0,507,501],[515,502,2,5],[515,503,4,5],[634,1,515,5001],[557,0,515],[515,507,4,7],[634,11,509,2,1],[557,8,509,14,2],[634,16,507,4,1],[557,17,507,13,4],[557,0,6,10,634]]),
([w11,w1,w5,w4,w0,w2],[[500,9,507,12],[503,525],[503,500],[654,1,500,9,14],[614,0,500,14,9],[503,21,2],[503,7,500],[654,1,720,3,511],[614,0,720,15,506],[503,24],[654,11,503,2,1],[614,8,503,20,2],[654,16,503,7,1],[614,17,503,13,0],[614,0,506,6]]),
([w11,w1,w3,w4,w0,w2],[[529,3,12],[503],[500,4],[531,16,1],[525,17,0],[529,3,5],[529,12,3],[531,11,1],[525,8,0],[503,7,500,502,24],[531,1,11],[525,0,8],[531,1,16],[525,0,17],[525,6,0]]),
([w1,w5,w3,w4,w0,w41,w2],[[503,583,5,507],[502,9,507,5],[503,7,507,3],[1,5,583,3],[507,15,3],[0,3,8,15],[503,502,2],[503,4],[513,503],[513],[8,569,0,503],[502,503],[513,1,502],[513,500,9],[8,9,0,14],[513,1,503],[513,503],[17,7,0,13],[513,503],[0,1,6,5001,513],[8,521,0]]),
([w1,w3,w4,w0,w41,w2],[[502,2,583,5,528,3],[503,4,583,3,511,12],[513,583,3,1],[504,15,517],[569,0,583,15,518],[513,511,4,7,503],[513,1,504],[513,504],[569,8,518,0],[513,1,504],[513,504],[569,17,518,0],[513,504,11],[569,0,513,504],[569,8,504,501]]),
([w101,w1,w3,w4,w0,w2],[[501,517,507,5],[501,525],[501,629],[635,11,501,504,1],[521,501,0],[502,9,20],[503,7,22],[635,1,807,3,514],[521,8,501],[521,503,22,7],[635,11,502,9,1],[521,17,8],[635,16,503,7,1],[521,8,17],[521,6,8]]),
([w1,w5,w3,w4,w9,w0,w2],[[503,532,5,507],[502,532,5,505],[503,532,3,500],[507,19,3],[1,5,11,3],[0,3,8,15],[503,500],[503,4],[503,500],[11,535,1,511],[8,530,0,506],[500,503],[503],[11,535,1,505,502],[8,530,0,505,502],[503,500,7],[16,535,1,500,503],[17,530,0,500,503],[10,513,1,500,511],[6,521,0,500,506],[0,1,6,10]]),
([w1,w5,w3,w9,w0,w2],[[503,4,532,5,502],[502,532,5,505],[505,509,19],[535,1,532,3,528],[530,0,532,15,510],[500],[502,505],[535,11,502,4,1],[530,8,502,22,4],[503],[535,11,502,505],[530,8,502,505],[535,10,500,7,505],[530,6,500,13,505],[530,0,510,6]]),
([w1,w5,w9,w0,w2],[[503,2,532,5,507,3],[19,532,3,500],[535,1,532,3,5001,5],[530,0,532,15,3],[24],[535,11,1,2,503],[530,8,5001,0,20,503],[535,10,500,7,511,1],[530,6,500,14,506,0],[530,0,6,10,535]]),
([w1,w5,w3,w4,w0,w16,w2],[[502,806,5,509],[502,9,505],[509,12,3],[1,5,16,3],[509,23,3],[0,3,8,15],[502,2],[502,666],[16,513,1],[502,531],[8,751,0,514],[502,505],[513,502],[513],[8,9,0,505,502],[16,13,1,7],[513,500,7,503,13],[17,7,0,13],[513,502],[0,1,6,510],[8,521,0,505,510]]),
([w1,w5,w3,w4,w0,w2,w6],[[3,609,5],[3,9,5,5000],[5000,12,7,3],[513,10,5001,3],[521,6,15],[5,515,3],[506],[510],[10,513,5001,504],[6,521,501],[503,501],[510,506,7,9],[10,14,510,9],[6,9,528,14],[502,505,9,5000],[10,13,506,7],[6,7,511,13],[503,5000,500,7],[521,513],[521],[521,513]]),
([w18,w1,w3,w4,w9,w0,w2],[[500],[2,520,503],[4,520,500],[520],[1,541,11,511],[0,527,8,506],[2,19,21,520,505],[4,19,18,520,500],[520,500],[1,545,11,19],[0,558,8,19],[505,500],[505,507],[11,20,1,2],[8,2,0,20],[500,509],[16,18,1,4],[17,4,0,22],[10,545,1,500,511],[6,558,0,500,506],[0,1,6,10]]),
([w18,w1,w3,w4,w0,w2],[[520,500],[520,505,2],[520,500,4],[545,1,11,504,5001],[558,0,5001,8,501],[520,19,505,2],[520,19,500,4],[545,1,520,19],[558,0,520,19],[507,509,520,2,4],[545,11,505,2,528,1],[558,8,505,20,510,2],[545,16,500,4,511,1],[558,17,500,22,506,4],[558,0,6,10,545]]),
([w11,w1,w3,w9,w0,w2],[[500,18,4],[500,502],[500,508],[655,1,500,4,16],[618,0,500,22,4],[502,21,2],[500,509,19],[655,1,723,3,511],[618,0,723,15,506],[500,502,24],[655,11,502,2,1],[618,8,502,20,2],[655,10,500,7],[618,6,500,13],[618,0,506,6]]),
([w1,w3,w4,w0,w179,w2],[[505,2,9],[500,4,7],[541,11,1],[504,517],[616,0,669,15,518],[500,7,4],[541,1,11],[504,666],[616,8,505,20],[541,1,16],[504,531],[616,17,500,22],[541,504,10],[616,0,541,504],[616,504,508,501]]),
([w104,w1,w3,w4,w0,w2],[[501,517,506],[527,501],[527,501],[574,10,501,504,1],[527,501,0],[510,2,14],[506,4,13],[574,1,811,3,514],[527,6,501],[506,13,4],[574,11,505,2,514],[527,501],[574,16,500,4,514],[527,501],[527,6,574,10]]),
([w1,w3,w4,w9,w0,w2,w6],[[2,3,21,5],[4,12,18,3],[19,722,3,506],[541,10,5001,3],[527,6,15],[5,520,3],[510,506],[629,506],[10,20,578,2],[6,2,578,20],[502,21,505,2],[525,506],[10,18,542,4],[6,4,542,22],[503,18,500,4],[10,541,542,504],[6,527,542,501],[506,501],[527,541],[527],[527,541]]),
([w55,w1,w3,w4,w0,w2],[[554,503],[554,505,2],[503,4,554],[642,1,507,504],[602,0,507,501],[554,3,505,2],[554,503,4,3],[642,1,554,3],[602,0,554,23],[503,507,4,509,2],[642,11,505,2,528,1],[602,8,505,14,510,2],[642,16,507,4,1],[602,17,507,22,4],[602,0,6,10,642]]),
([w1,w5,w3,w4,w0,w2],[[515,3,5],[515,3,5],[515,12,3],[513,11,1],[521,8,0],[503,525],[503,4],[513,1,11],[521,0,8],[503,502],[513,1,11],[521,0,8],[513,1,16],[521,0,17],[521,6,0]]),
([w1,w3,w4,w9,w0,w2],[[520,3,5],[520,12,3],[520,19,3],[541,11,1],[527,8,0],[503,502,2,4],[503],[541,1,11],[527,0,8],[500,7],[541,1,16],[527,0,17],[541,1,10],[527,0,6],[527,6,0]]),
([w1,w3,w4,w0,w174,w2],[[502,2,728,5,528,3],[511,4,7],[531,16,504],[504,511],[625,0,728,15,518],[502,9,500,4,2,511],[531,16,504],[531,504],[625,8,518,0],[531,504],[531,504],[625,17,500,13,518],[531,504,1],[625,0,531,504],[625,0,504,501]]),
([w98,w1,w3,w4,w0,w2],[[501,517,509,12],[501,521],[501,527],[663,1,501,504,16],[525,501,17],[502,14,2],[500,22,7],[663,1,824,3,514],[525,8,0],[500,7,22],[663,11,502,2,1],[525,0,8],[663,16,500,7],[525,0,6],[525,6,0]]),
([w11,w73,w1,w3,w4,w0,w2],[[500,503],[3,500,610,12,507],[503],[500,4],[1,592,16,511],[0,582,17,506],[5,503,529,507,3],[503,500],[503,7],[1,531,11,511],[0,525,8,506],[502,610,5,505],[503,610,3,500],[1,5,11,3],[0,3,8,15],[503,500],[11,592,1,505,502],[8,582,0,505,502],[16,592,1,500,503],[17,582,0,500,503],[0,1,6,10]]),
([w11,w73,w1,w3,w0,w2],[[502,505],[500,4,610,12,3,502],[503],[592,1,502,4,16],[582,0,502,22,4],[503,505,7,509,3],[500],[592,1,505,7,11],[582,0,505,13,7],[502,24,27],[592,1,610,3,528],[582,0,610,15,510],[592,11,502,27,1],[582,8,502,30,0],[582,0,510,6]]),
([w11,w1,w3,w4,w0,w16,w2],[[3,502,726,12,509],[502,9],[502,541],[1,531,16],[502,513],[0,767,17,514],[2,3,726,5],[509,12,3],[1,5,16,3],[509,23,3],[0,3,8,15],[7,502,2,505],[531,502],[531],[8,2,0,26],[16,13,1,7],[503,13,500,7],[17,7,0,13],[531,502],[0,1,6,510],[8,525,0,505,510]]),
([w11,w1,w3,w4,w0,w2,w6],[[3,506,727,12,5000],[506,521],[506,4],[10,531,506,504],[6,525,506,501],[500,506,501,5000],[2,3,21,5],[12,7,3,506],[531,10,5001,3],[525,6,15],[5,529,3],[7,506,510,24],[10,20,510,2],[6,2,528,20],[502,21,505,2],[10,13,542,7],[6,7,542,13],[503,500,7,506],[525,531],[525],[525,531]]),
([w15,w1,w3,w4,w0,w16,w2],[[504],[2,512,9,575],[4,5000,7,511,5002],[1,512,16],[522],[0,519,17,514],[2,23,9,522,505],[4,5000,7,23,522],[1,23,16,512],[522,504],[0,533,8,23],[7,9,4,2],[512,504],[512],[8,2,0,26],[16,13,1,4],[13,504],[17,4,0,13],[512,504,509],[0,1,6,504,512],[8,533,0,504,518]]),
([w15,w1,w3,w4,w0,w2],[[522,504],[512,522],[5000,4,503,7,500,5002],[512,16,1],[533,0,17,501],[512,522,505,2],[522,5000,4,23],[512,16,1],[533,0,522,23],[509,9,505,2],[512,1,509,2],[533,8,505,20,510,2],[512,1,16],[533,17,0,13,5000],[533,0,512,6]]),
([w19,w1,w3,w4,w0,w26],[[501,17,0],[508],[501,0,17],[637,11,501,514,1],[508],[502,14,20],[509,12,3],[637,1,817,3,514],[501,509,3],[502,20,14],[637,11,502,26,1],[508],[637,16,514,1],[501,6,8],[637,11,501,6]]),
([w1,w47,w3,w4,w0,w21,w2],[[3,566,5,5002],[3,14,5,5000],[4,12,7,3],[1,5,11,3],[5000,15,695,3,504],[0,3,8,15],[504],[7,513,4,666],[11,513,1],[528],[8,570,0,514],[7,14,4,500],[11,14,1,513],[504,528,14],[8,560,0,14],[513,504],[513],[17,4,0,33],[513,504,10],[0,1,6,504,513],[17,560,0,504,518]]),
([w1,w47,w3,w4,w0,w2],[[502,517,509,5],[502,14,509,5],[509,12,3],[513,11,1],[560,0,695,15,509],[504],[513,502,629],[513,1,11],[560,8,502,501,0],[513,500,4,7,502,14],[513,1,11],[560,8,502,14,0],[513,1,10],[560,17,500,13,506,4],[560,0,513,10,1]]),
([w25,w1,w3,w4,w0,w16,w2],[[3,511,522,5002,12],[2,546,9,513],[504],[1,546,16],[511,513],[0,519,17,514],[2,3,9,5],[12,13,3,511],[1,5,16,3],[23,577,3,504],[0,3,8,15],[13,9,505,2],[546,504],[546],[8,2,0,26],[16,13,1,546],[511,13,504],[17,559,0,13],[546,504,11],[0,1,6,504,546],[8,559,0,504,518]]),
([w25,w1,w3,w4,w0,w2],[[500,517,5002,12],[546,500,521],[504],[546,16,1],[559,0,500,501,17],[2,3,577,5,505],[500,12,13],[546,11,1],[559,0,577,15,506],[500,13,505,9],[546,1,11],[559,8,505,20,506],[546,1,16],[559,17,500,13],[559,0,546,506,6]]),
([w1,w3,w4,w0,w16,w2,w24],[[2,3,9,5],[22,12,13,3],[1,5,16,3],[23,813,3,518],[0,3,8,15],[5002,12,522,3,514],[13,9,22,2],[638,518],[604,638],[8,2,0,26],[502,9,505,2],[16,13,1,33],[503,13,500,22],[519,514],[519],[548,518],[0,1,638,519],[638,1,16],[8,519,0],[518,514],[519,514,17]]),
([w19,w1,w3,w4,w0,w21,w2],[[3,514,566,5002,5],[570],[7,503,4,500],[11,534,1],[501,514,504,518,510],[514,0],[20,3,14,5],[4,12,7,3],[1,5,11,3],[15,820,3,518],[570,8,514],[7,14,4,20],[11,14,1,26],[502,14,505,20],[8,570,514],[534,518],[544,534],[6,4,8,33],[603,518],[8,1,6,570],[570,8,514]]),
([w1,w3,w4,w0,w26,w6],[[528,20,14],[5000,4,12,816,3],[556,10,5001,3],[501,5001,3,6],[501,0,17],[528,14,20],[556,834,26,10],[508],[501,502,0],[556,5001,4,10],[501,6,511,7],[501,17,0],[556,10,501,6],[508],[556,501,8]]),
([w1,w3,w4,w0,w2,w60],[[505,2,9],[5000,4,12,671,3],[556,16,1],[519,17,0],[501,517],[505,9,2],[556,1,10],[519,0,6],[501,604],[556,1,16],[519,0,17],[501,503,5000,500],[519,6,0],[556,501,11],[519,501,8]]),
([w43,w1,w3,w4,w0,w2],[[501,517,518],[519,534],[501,500,4,503],[519,534,10],[519,501,0],[510,2,9],[4,12,815,3],[534,16,1],[519,8,501],[510,9,2],[534,1,10],[519,501],[534,1,16],[519,8,501],[519,534,10]]),
([w46,w1,w3,w4,w0,w2],[[562,504],[511,505,9,502],[608,562],[608,16,1],[627,0,511,501,17],[562,23,5],[562,503,4,5],[608,16,1],[627,0,562,23],[503,7,511,4],[608,1,10],[627,8,0,14],[608,1,16],[627,17,511,22],[627,0,608,10,1]]),
([w1,w3,w157,w4,w0,w2],[[505,2,21],[505,19,517],[503,4,677,3,506,12],[664,1,677,3,528],[590,17,0],[501],[503,13,590,505,2],[664,11,505,2],[590,0,6],[590,505,525],[664,10,505,504],[590,0,6],[664,16,506,4],[590,0,17],[590,6,0]]),
([w1,w154,w3,w4,w0,w2],[[502,517,509,12],[502,21,20],[503,4,730,3,511,12],[546,11,509,3],[628,0,730,15,509],[504],[546,502,527],[546,16,11],[628,0,502,501,17],[503,7,502,20,4],[546,16,11],[628,8,502,20,0],[546,11,16],[628,17,511,13],[628,0,546,10,11]]),
([w1,w3,w4,w0,w91,w2],[[502,2,729,5,510,3],[5000,4,12,729,3],[534,16,1],[504,514],[519,8,514],[502,9,510,2],[534,1,504],[519,534],[519,514],[534,1,16],[504,503,13,500],[519,8,6],[534,501],[519,6,8],[519,6,8]]),
([w96,w1,w3,w4,w0,w2],[[501,517,509,5],[501,543],[501,500,18,503],[534,501,1],[548,501,0],[502,9,2],[509,12,3],[534,11,504],[548,8,501],[502,2,9],[534,504],[548,501],[534,11,10],[548,8,6],[548,6,8]]),
([w19,w110,w1,w3,w4,w0,w2],[[501,504,514,518,511],[3,514,825,5,5002],[603],[7,503,4,500],[10,534,16],[514,0],[3,518,540,5],[14,502,20,505],[534],[518,1],[6,603,8],[20,3,14,5],[4,12,7,3],[534,16,518],[603,8,514],[7,14,4,20],[10,14,16,26],[8,603,514],[16,534,518],[6,4,8,33],[8,16,6,10]]),
([w8,w1,w3,w4,w0,w2,w6],[[501],[2,9,510],[4,5000,7,506],[538,10,707],[538,6,551],[526],[2,9,5,526],[4,5000,7,5,526],[538,10,551,526,504],[538,6,526,501],[526,501],[7,9,4,2],[10,14,504,551],[6,2,501,538],[21,501,5000],[10,13,504,551],[6,4,501,538],[5000,18,501],[538,551],[538],[538,551]]),
([w8,w1,w3,w4,w0,w2],[[526,501],[2,502,9,505,5000],[5000,4,503,7,500],[538,551],[538,6,0],[526,2,5],[526,5000,4,5],[538,551,10,1],[538,6,0],[7,9,4,2,5000],[551,1,10],[538,0,6],[551,1,10],[538,0,6],[538,6,0]]),
([w1,w20,w3,w4,w0,w2,w6],[[3,526,12,5000],[3,21,5,5000],[4,12,7,3],[553,10,504],[543,6,501],[5,696,3,501],[501],[7,4,506,5000],[10,543,553],[6,543,553],[510],[7,4,21,5000],[10,21,504,553],[6,21,501,543],[501,510,21],[10,13,504,553],[6,4,501,543],[18,501],[543,553],[543],[543,553]]),
([w1,w20,w3,w4,w0,w2],[[502,517,509,12],[502,21,509,5],[509,12,3],[553,11,509,3],[543,8,509,15],[501],[502,500,4,503],[543,553],[543,553],[502,21,5000,4],[543,553,502,5001],[543,502],[553,11,10],[543,8,6],[543,6,8]]),
([w12,w1,w3,w4,w0,w2,w6],[[3,506,526,5000,12],[2,506,510,9],[501],[544,10,615],[544,6,576],[506,615],[2,3,9,5],[12,18,3,506],[576,10,504],[544,6,501],[5,567,3,501],[9,18,2,506],[10,14,504,576],[6,2,501,544],[21,501],[10,18,504,544],[6,18,501,544],[506,18,501],[544,576],[544],[544,576]]),
([w12,w1,w3,w4,w0,w2],[[500,517,5000,12],[500,505,9,502],[501],[544,576],[544,6,0],[2,3,567,5,5000],[500,12,18],[576,11,1],[544,8,0],[500,9,18],[576,1,11],[544,0,8],[576,1,10],[544,0,6],[544,6,0]])]
noncomputable def s7_D6 : List StD := [
([w1,w3,w4,w0,w180],[[643,3,12],[643,12,3],[650,1,643,3],[643,3,15],[643,503,4,7],[650,11,502,2,1],[501,8,0],[650,16,503,4,1],[501,17,0],[650,1,501,6]]),
([w38,w1,w3,w4,w0,w2,w6],[[5],[21],[18],[10,504,516],[6,501,508],[503,501],[2,12,3],[4,3,12],[15,3],[3,15],[3,515],[7,2,4],[14,2],[2,14],[502,2,5000],[13,4],[4,13],[503,4],[597,10],[1],[0]]),
([w1,w3,w49,w4,w0,w59,w2],[[19,12],[19,12],[4,28,12],[15,12],[15,12],[12,15],[2],[503,4,21],[11,5002,21],[509,21,505],[8,0],[819,7],[572,11,504],[572,633,504],[6,0],[22,4],[22,4],[4,0,17],[1],[0,6],[0,8]]),
([w7,w1,w3,w50,w0,w21,w2],[[5],[21],[697],[1,5001,713],[502,18],[0,17],[25,2,3],[4,3,7],[1,3,11],[3,18],[3,8,0],[7,2,4],[11,2,1],[502,2,18],[2,0,8],[31,4,1],[512,4],[4,0,6],[16],[1,6,0],[17,0]]),
([w19,w10,w1,w49,w4,w0,w2],[[503,21],[15,12],[2],[22,4],[11,1],[0],[5],[823],[18],[1,11],[6,8],[19,12],[28,4,12],[1,12,15],[12,15],[14,4,20],[14,1,10],[6,8],[16,4,1],[4,8,6],[1,6,8]]),
([w7,w1,w3,w4,w0,w178,w2],[[5],[9],[4,18],[1,16],[5000],[0,17],[25,2,3],[4,3,7],[1,3,11],[505,3,665],[3,8,0],[7,2,4],[11,2,1],[517,2,667],[2,0,8],[16,4,1],[13],[4,0,17],[10],[1,6,0],[524,0,5000]]),
([w102,w10,w1,w3,w4,w0,w2],[[555,586,501],[15,12],[14,21],[22,4],[10,1],[0],[5],[14,21],[13],[1,11],[6,501,586],[19,12],[28,4,12],[1,12,15],[12,15],[14,4,20],[11,1],[6,14,21],[16,4,1],[4,22],[1,6,10]]),
([w1,w5,w49,w0,w2],[[584,12,5],[584,19,5],[686,1,584,12],[645,0,584,15],[503,505,2],[686,11,503,4,1],[645,8,503,22,4],[686,10,505,7],[645,6,505,14],[645,0,510,6]]),
([w7,w1,w3,w4,w0,w176,w2],[[12],[9],[4,18],[1,504,715],[715,504],[0,17],[25,2,3],[4,3,7],[1,3,11],[528,3,665],[3,8,0],[7,2,4],[11,2,1],[808,2,667],[2,0,8],[18,4],[18,4],[4,0,17],[16],[1,6,0],[17,0]]),
([w17,w1,w3,w4,w0,w59,w2],[[3,12],[2],[7,4],[11,504,572],[549,504],[8,0],[3,12],[4,3,12],[15,3],[15,3],[3,15],[7,4],[11,5001,21],[502,21,5000],[8,0],[22,4],[22,4],[4,0,17],[1],[0,6],[0,8]]),
([w17,w10,w1,w4,w0,w16,w2],[[721],[2,12,9],[9,2],[36,2,1],[14],[2,0,8],[3],[7],[1,5001,549],[503,21],[0,8],[28,4,12],[1,12,15],[12,21],[12,15],[16,4,1],[503,4,21],[4,0,17],[11],[1,6,0],[8,0]]),
([w17,w1,w4,w0,w16,w2],[[3,2,12,9],[7,9,4,2],[549,1,502],[502,5000,14],[8,2,0,26],[4,12,7,3],[1,15,16,3],[828,23,3],[0,3,8,15],[16,13,1,4],[503,13,21,4],[17,4,0,13],[549,502],[0,1,6,5001,549],[8,21,0]]),
([w17,w1,w3,w4,w0,w21,w2],[[3,5,12],[2],[7,4],[11,1],[502,541,733],[8,0],[3,12],[4,3,12],[1,3,15],[15,3],[3,15],[7,4],[11,1],[502,21,5000],[8,0],[31,4,1],[13],[4,0,17],[16],[1,6,0],[17,0]]),
([w17,w1,w3,w4,w0,w2,w6],[[3,5,12],[2],[7,4],[10,504,516],[6,501,508],[502,501,5000],[3,12],[4,3,12],[15,3],[3,15],[3,537],[7,4],[10,5001,21],[6,21],[21,502],[13,4],[4,13],[503,4],[587,10],[1],[0]]),
([w1,w3,w4,w0,w35,w2,w31],[[2,25,3],[4,3,7],[23,3],[23,3],[3,17,19],[3,19],[7,2,4],[20,2],[20,2],[2,17,20],[2,20],[16,4,13],[13,4],[4,13],[4,13],[1],[16,17],[512,16,504],[524,17,501],[524,568,714],[0]]),
([w11,w10,w1,w3,w0,w59,w2],[[810],[4,12,19],[9],[11,4,22],[22,4],[4,17,0],[3],[2,21],[573,7],[13],[0,8],[2,12,19],[15,12],[15,12],[12,15],[11,2,20],[20,2],[2,0,8],[1],[0,6],[0,8]]),
([w7,w1,w3,w4,w0,w31,w24],[[15],[14],[13,5000],[1,16],[524],[502,17],[25,2,3],[19,3],[1,3,11],[3,8,0],[5001,3,17],[13,2,22],[11,2,1],[2,0,8],[502,2,17],[16,1],[34,13,0],[4],[1,16],[16,1],[502,0,17]]),
([w72,w7,w1,w3,w4,w0,w2],[[784,515],[3,19],[2,512,515],[4],[1,16],[0,17],[5],[9],[13,500],[1,16],[0,17],[25,2,3],[19,3],[1,3,11],[3,8,0],[13,2,22],[11,2,1],[2,0,8],[16,1],[17,0],[1,6,0]]),
([w7,w1,w3,w4,w0,w31,w6],[[15],[14],[4,18],[10,714],[524],[502,17],[25,2,3],[4,3,7],[23,3],[3,6,19],[3,17],[7,2,4],[10,2,20],[2,20],[502,2,17],[13,4],[4,13],[17,4,18],[512,6],[1],[512,17,0]]),
([w7,w1,w3,w4,w0,w2,w183],[[12],[9],[4,18],[10,16],[6,17],[5000],[25,2,3],[4,3,7],[23,3],[3,17,19],[505,3,708],[7,2,4],[10,2,16],[2,17,6],[517,2,709],[16,4,13],[4,13],[507,4],[16,6,17],[1],[0]]),
([w105,w7,w1,w3,w4,w0,w2],[[524,568,632],[19,3],[20,2],[13,4],[10,16],[17],[12],[9],[4,18],[10,16],[0,501,568],[25,2,3],[4,3,7],[23,3],[3,8,0],[7,2,4],[10,2,16],[2,0,8],[16,4,13],[4,0,13],[0,10,16]]),
([w7,w1,w5,w4,w0,w2,w6],[[5],[2,609],[7,506,9],[14,9],[9,14],[502,9,5000],[2,609],[19,3],[23,3],[3,6,19],[3,515],[4],[10,2,20],[2,20],[680,2],[13,7],[7,13],[680,7],[596,10],[1],[0]]),
([w11,w10,w1,w3,w0,w2,w6],[[18],[4,12,19],[9],[10,4,22],[4,22],[500,4,5000],[3],[2,21],[13,7],[7,13],[503,7],[2,12,19],[15,12],[12,15],[12,537],[10,2,20],[2,20],[21,2],[580,10],[1],[0]]),
([w25,w7,w1,w3,w4,w0,w2],[[529,733,515],[3,19],[2,512,745],[4],[1,16],[0,17],[5],[9],[13,500],[1,16],[0,17],[25,2,3],[19,3],[1,3,11],[3,8,0],[13,2,30],[11,2,1],[2,0,8],[16,1],[17,0],[1,6,0]]),
([w53,w1,w3,w4,w0,w21,w2],[[5],[9],[4,516,697],[1,504,516],[5000],[0,514,681],[2,15,3],[4,3,15],[1,3,15],[15,3],[3,15],[7,2,4],[11,2,1],[14,2],[2,0,8],[31,4,1],[13],[4,0,17],[10],[1,6,0],[17,0]]),
([w37,w10,w1,w3,w4,w0,w2],[[504],[500,12,804],[21,2],[577,4],[11,1],[8,0],[23],[2,21],[13],[1,11],[0,8],[2,12,9],[28,4,12],[1,12,15],[12,15],[9,2],[11,2,1],[2,0,8],[16,4,1],[4,0,17],[1,6,0]]),
([w37,w1,w3,w4,w0,w16,w2],[[3,23,12],[549,2],[7,13,4],[516,1,504],[503],[8,0],[2,12,9],[4,13],[1,12,15],[23,12],[12,15],[9,2],[36,2,1],[21],[2,0,8],[16,4,1],[13,4],[4,0,17],[11],[1,6,0],[8,0]]),
([w37,w1,w3,w4,w0,w2],[[23,577,12],[21,549,2,515],[13,577,4,541],[11,549,1],[8,508,0,501],[2,19,9,12],[4,12,13,23],[1,15,11,12],[0,12,8,15],[13,9,4,2],[11,21,1,2],[8,2,0,26],[16,13,1,4],[17,4,0,13],[0,1,6,549]]),
([w7,w23,w3,w4,w0,w21,w2],[[3,504,5],[9],[4,500,15],[1,504,15],[15,504],[0,15,17],[2,25,3],[4,3,7],[1,3,11],[665],[3,8,0],[7,2,4],[11,2,1],[2,5000],[2,0,8],[31,4,1],[22],[4,0,17],[507],[1,6,0],[17,0]]),
([w7,w23,w3,w4,w0,w2],[[3,15,505,504],[566],[4,15,500,5000],[1,15,685,44],[0,700,17,15],[2,3,505,5001],[4,19,7,3],[1,23,11,3],[0,3,8,19],[7,507,4,2],[11,20,1,2],[8,2,0,20],[685,1,507,4],[17,4,0,22],[0,1,6,685]]),
([w7,w1,w47,w4,w0,w21,w2],[[5],[2,566],[4,500,14],[1,504,14],[14,504],[0,14,17],[2,25,3],[4,3,7],[1,3,11],[3,695],[3,8,0],[7,2,4],[11,2,1],[667],[2,0,8],[31,4,1],[13],[4,0,17],[10],[1,6,0],[17,0]]),
([w25,w10,w1,w3,w0,w16,w2],[[7],[4,12,28],[2,4,9],[1,4,16],[786],[4,17,0],[3],[2,505,13],[1,504,13],[13,504],[0,8],[2,12,9],[1,12,15],[12,577],[12,15],[36,2,1],[20],[2,0,8],[11],[1,6,0],[8,0]]),
([w25,w10,w1,w3,w0,w2],[[500,5000,7],[500,577,4],[2,765,9,4,746],[1,22,16,4],[0,4,17,22],[500],[2,13,21,505],[1,13,11,573],[0,743,8,13],[2,19,9,12],[1,15,11,12],[0,12,8,15],[11,20,1,2],[8,2,0,20],[0,1,6,506]]),
([w7,w1,w3,w4,w0,w24,w6],[[5],[9],[13,542,5000],[10,679,712],[6,501,5002],[0,501,5000],[25,2,3],[19,3],[23,3],[5001,3,6],[0,3,8],[13,2,22],[10,2,20],[6,2,528],[8,2,0],[13,33],[4],[507,0],[512,6],[1],[512,0,17]]),
([w7,w1,w3,w4,w0,w2,w184],[[5],[9],[4,500,5000],[1,504,712],[0,501,681],[502,501,5000],[25,2,3],[4,3,7],[1,3,11],[3,8,0],[3,517],[7,2,4],[11,2,1],[2,0,8],[502,2,505],[13,4],[4,0,13],[18],[1,6,0],[16],[17]]),
([w43,w10,w1,w3,w4,w0,w2],[[501,518],[15,12],[14,2],[22,4],[10,1],[0],[3],[2,505],[7],[1,504,716],[742,8,501],[2,12,9],[28,4,12],[1,12,15],[12,15],[9,2],[14,2],[2,14],[16,4,1],[4,8,22],[1,10]]),
([w7,w138,w1,w3,w4,w0,w2],[[501],[5],[21],[13,18],[1,16],[6,17],[19,3],[20,2],[13,18],[10,1],[0,6,17],[25,2,3],[19,3],[1,3,11],[3,17,19],[13,2,18],[11,2,1],[2,17,6],[16,1],[17,13,18],[1,6,17]]),
([w7,w1,w3,w4,w0,w172,w2],[[5],[9],[4,506,503],[1,504,782],[502,504,514],[6,17],[25,2,3],[4,3,7],[1,3,11],[23,3],[3,17,19],[7,2,4],[11,2,1],[20,2],[2,17,6],[13,4],[13,4],[4,13],[16],[1,6,17],[0,17,6]]),
([w44,w1,w3,w4,w0,w2,w6],[[12],[9],[4,506,5000],[10,508,516],[6,516,508],[5000],[2,5,3],[4,3,7],[5,3],[3,6,19],[5,3],[7,2,4],[10,2,20],[2,20],[21,2],[13,4],[4,13],[18,4],[736,10],[1],[0]]),
([w27,w10,w1,w3,w4,w0,w2],[[501],[500,12,772],[21,2],[567,4],[11,10],[8,6],[5],[2,21],[18],[10,11],[6,8],[2,12,9],[28,4,12],[15,12],[12,15],[9,2],[11,2,14],[2,14],[10,4,11],[4,8,6],[11,6,8]]),
([w27,w1,w3,w4,w0,w2,w6],[[3,5,12],[21,2],[7,18,4],[598,10],[508,6,653],[503],[2,5,9],[4,5,12],[5,12],[5,15],[5,12],[9,2],[14,2],[2,14],[21,2],[10,4,18],[4,22],[18,4],[598,10],[11],[8]]),
([w27,w1,w3,w4,w0,w2],[[5,567,12],[21,502,2,505],[18,567,4,570],[11,598,10,653],[8,598,6],[2,19,9,5],[4,12,18,5],[653,11,567,12],[598,8,567,15],[9,4,2],[11,14,5001,2,653],[8,2,14,598],[10,18,11,4],[6,4,8,22],[8,11,6,10]]),
([w7,w8,w3,w4,w0,w2,w6],[[3,501,5],[9],[4,5,18],[5,504],[5,501],[5,501],[2,25,3],[4,3,7],[23,3],[3,6,19],[708],[7,2,4],[10,2,20],[2,20],[2,5000],[13,4],[4,13],[18,4],[698,10],[1],[0]]),
([w7,w8,w3,w4,w0,w2],[[3,5,505,501],[526],[4,18,5,5000],[1,5,5001,777,504],[0,5,698,501],[2,3,505],[4,19,7,3],[1,23,10,3],[0,3,6,19],[7,4,2,5000],[10,20,1,2],[6,2,0,20],[10,13,1,4],[6,4,0,13],[0,1,6,10]]),
([w7,w1,w20,w4,w0,w2,w6],[[5],[2,526],[4,18],[10,504,21],[6,501,21],[21,501],[2,25,3],[4,3,7],[23,3],[3,6,19],[3,696],[7,2,4],[10,2,20],[2,20],[709],[13,4],[4,13],[18,4],[735,10],[11],[8]]),
([w12,w10,w1,w3,w0,w2,w6],[[7],[4,12,28],[2,4,9],[22,4],[4,6,22],[755],[3],[2,18,24],[10,504,18],[6,501,18],[18,501],[2,12,9],[15,12],[12,15],[12,567],[14,2],[2,14],[21,2],[701,10],[1],[0]]),
([w12,w10,w1,w3,w0,w2],[[500,5000,7],[500,567,4],[2,500,4,731,9],[1,22,10,4],[0,4,6,22],[500],[2,21,18],[1,18,11,785],[0,18,8,701],[2,19,9,12],[1,15,11,12],[0,12,8,15],[11,14,1,2],[8,2,0,14],[0,1,6,10]]),
([w12,w7,w1,w3,w4,w0,w2],[[500,502],[3,19],[2,505,502],[4],[1,10],[0,6],[5],[9],[18,500],[1,504,783],[0,501,740],[25,2,3],[19,3],[1,3,11],[3,8,0],[2,18],[11,2,1],[2,0,8],[10,1],[6,0],[1,6,0]]),
([w65,w1,w5,w0,w2],[[584,500,19],[500,507,24],[688,1,500,7,14],[649,0,500,14,7],[584,3,5],[688,1,584,3],[649,0,584,15],[688,11,511,1],[649,8,506,0],[649,0,506,6]]),
([w1,w84,w3,w4,w0,w2,w6],[[3,5],[3,5],[4,3,7],[5,3],[3,6,19],[5,3],[2],[7,4],[10,504,516],[6,501,508],[502,501,5000],[7,4],[14,9],[9,14],[502,9,5000],[13,4],[4,13],[507,4,500],[601,10],[1],[0]]),
([w14,w1,w5,w3,w0,w2,w6],[[12],[18],[7,9,506],[13,7],[7,13],[500,7,507],[3,5],[3,5],[5,3],[3,6,23],[5,3],[2],[10,4,22],[4,22],[503,4],[14,9],[9,14],[732,9],[600,10],[1],[0]]),
([w1,w3,w161,w4,w0,w21,w2],[[2,5,14],[3,5,15],[4,5,12],[5,12],[15,5],[5,15],[14,2],[7,2,4],[11,2,1],[14,2],[2,0,8],[7,4],[11,1],[505],[8,0],[31,4,1],[13],[4,0,17],[10],[1,6,0],[17,0]]),
([w14,w1,w3,w88,w0,w16,w2],[[12],[2,9],[7],[1,16],[13,504],[0,17],[2,5,3],[4,3,23],[5,3],[23,3],[3,8,0],[9,2],[36,2,1],[14],[2,0,8],[16,4,1],[802],[4,0,8],[10],[1,6,0],[8,0]]),
([w14,w1,w3,w4,w0,w26,w6],[[12],[20,14],[7],[797,10,830],[542,6],[0,17],[3,5],[4,3,29],[5,3],[3,5],[5,3],[14,4,20],[14,26],[2],[509,0],[10,4,22],[6,4,542],[17,4,0],[536,6],[1],[536,0,8]]),
([w14,w1,w3,w4,w0,w2,w60],[[12],[2,9],[7],[1,16],[0,17],[500,501,507],[2,5,3],[4,3,29],[5,3],[3,17,0],[3,517],[9,2],[14,2],[2,0,14],[21],[16,4,1],[4,0,17],[503,4,500],[1,6,0],[11],[8]]),
([w43,w14,w1,w3,w4,w0,w2],[[501,518],[23,3],[14,2],[22,4],[10,1],[0],[12],[2,9],[7],[1,16],[8,501,705],[2,5,3],[4,3,29],[5,3],[3,8,23],[9,2],[14,2],[2,14],[16,4,1],[4,8,22],[1,10]]),
([w14,w1,w3,w4,w0,w91,w2],[[12],[2,9],[7],[1,16],[500,504,514],[8,6],[2,5,3],[4,3,29],[5,3],[23,3],[3,8,23],[9,2],[14,2],[14,2],[2,14],[16,4,1],[22,4],[4,8,6],[11],[1,6,8],[0,8,6]]),
([w1,w3,w162,w4,w0,w2,w6],[[2,5,21],[3,12,5],[4,5,12],[5,12],[5,15],[5,12],[21,2],[7,2,4],[10,2,20],[2,20],[21,2],[7,4],[10,508,516],[6,516,508],[505],[13,4],[4,13],[18,4],[763,10],[11],[8]]),
([w14,w36,w1,w3,w4,w0,w2],[[500,507],[12],[21,505,5000],[7],[1,16],[0,17],[5,3],[2],[4,500,503],[1,10],[0,6],[3,5],[4,3,29],[5,3],[3,17,0],[4,21],[10,1],[6,0],[16,4,1],[4,0,17],[1,6,0]]),
([w14,w1,w3,w40,w0,w2,w6],[[12],[2,9],[7],[18,10,504],[18,6,501],[18,501],[2,5,3],[5,3],[5,3],[3,6,23],[5,3],[9,2],[14,2],[2,14],[21,2],[10,4,22],[4,22],[774],[764,10],[16],[17]]),
([w1,w85,w3,w4,w0,w2,w24],[[3,5,12],[3,12],[12,3],[1,3,11],[3,8,0],[12,3],[2],[13,22],[11,1],[8,0],[502,501,5002],[14,22,13],[11,1],[8,0],[502,14,528],[13,1,10],[34,13,0],[4],[1,10],[575,1,504],[17]]),
([w19,w1,w3,w166,w4,w0,w2],[[3,12],[2],[501,510],[13,18],[10,1],[0],[3,12],[5,3,12],[12,3],[1,3,15],[3,15],[14,20],[14,18,13],[14,1,10],[8,14,32],[4],[16,1],[8,501,508],[16,1],[6,8],[1,6,8]]),
([w1,w5,w3,w4,w0,w34,w2],[[3,678],[3,12],[12,3],[15,3],[15,3],[3,15],[2],[4],[11,504,523],[503,504,514],[6,0],[7,9],[11,9,14],[14,9],[9,0,14],[16,7,11],[13,7],[7,0,13],[1],[0,6],[0,8,6]]),
([w1,w3,w4,w9,w0,w34,w2],[[2,12,3],[4,3,12],[19,3],[15,3],[15,3],[3,15],[2,4],[9],[11,2,16],[20,2],[2,0,6],[7],[16,4,11],[22,4],[4,0,6],[523,11,504],[514,504],[6,0],[1],[0,6],[0,8,6]]),
([w11,w1,w3,w4,w0,w34,w2],[[3,12],[9],[4],[11,16],[500,504,514],[0,501,564],[2,12,3],[12,3],[15,3],[15,3],[3,15],[7,2,24],[11,2,16],[20,2],[2,0,6],[16,7,11],[13,7],[7,0,13],[1],[0,6],[0,8,6]]),
([w32,w1,w5,w3,w4,w0,w2],[[5],[501,503],[9,505,502],[7,500,503],[11],[8],[3,675],[3,12],[12,3],[1,3,15],[3,15],[2],[4],[10,1],[6,0],[7,9],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w32,w1,w3,w4,w9,w0,w2],[[5],[2,21],[4,18],[501,500],[11],[8],[2,12,3],[4,3,12],[19,3],[1,3,15],[3,15],[2,4],[9],[10,2,1],[2,0,6],[7],[10,4,1],[4,0,6],[10,1],[6,0],[1,6,0]]),
([w32,w11,w1,w3,w4,w0,w2],[[501,500],[5],[2,21],[7,500,503],[11],[8],[3,12],[9],[4],[1,504,523],[0,501,571],[2,12,3],[12,3],[1,3,15],[3,15],[7,2,24],[10,2,1],[2,0,6],[13,1,7],[7,0,13],[1,6,0]]),
([w13,w28,w3,w4,w0,w2],[[15,5,508,557,503],[2,502,9,5],[4,503,7,5],[1,5,11],[515],[2,19,9,15],[4,15,7,23],[1,15,11,19],[0,557,507],[7,9,4,2],[11,14,1,2],[557,0,585,14],[16,13,1,4],[557,0,595,13],[0,1,10,557]]),
([w13,w1,w5,w9,w0,w2],[[530],[2,503,18,507],[14,506,7],[1,690,11],[532],[2,15,18,532,507],[532,19,15],[1,15,11,19],[0,530,532],[507,506,24],[11,18,1,2],[530,0,595,20],[10,14,1,7],[530,0,506,14],[0,1,10,530]]),
([w13,w1,w5,w3,w4,w0,w6],[[3],[6,579,501],[14,9],[13,7],[10,6,689],[0,8,689],[15,609],[19,15],[15,7,23],[15,10,19],[0,15,35],[2],[4],[10,611,523],[595,0],[7,9],[14,9],[585,0],[13,7],[595,0],[1]]),
([w13,w1,w3,w4,w9,w0,w6],[[3],[2,21],[4,18],[6,542],[10,6,691],[0,8,691],[2,15,19],[4,18],[19,15],[15,10,19],[0,15,35],[2,4],[9],[10,2,20],[21,2],[7],[10,4,18],[18,4],[10,611,523],[0,501],[1]]),
([w13,w11,w1,w3,w4,w0,w6],[[6,579,501],[3],[2,21],[13,7],[10,6,692],[0,8,692],[19,15],[9],[4],[10,611,523],[0,501,5000],[2,15,19],[15,7,23],[15,10,19],[0,15,35],[7,2,24],[10,2,20],[21,2],[13,7],[507,0],[1]]),
([w13,w1,w3,w4,w16,w6],[[519],[2,6,9,835],[4,6,7,511],[10,563,6,611,579],[1,523,16,6],[2,19,9,15],[4,15,7,23],[670,23,15],[1,563,16],[7,9,4,2],[604,523],[585,563,509,1],[10,13,611,506],[16,18,1,4],[519,563]]),
([w28,w1,w3,w4,w0,w2,w6],[[3],[2,9],[4,7],[516,10,504],[508,6,501],[501,507],[2,5,9],[4,5,7],[5,10,5001],[5,6],[5,515],[7,2,4],[14,2],[2,14],[502,2,5000],[13,4],[4,13],[503,4],[557,10],[1],[0]]),
([w1,w5,w9,w0,w2],[[532,3,5],[809,19,3],[535,11,1],[530,8,0],[503,500,24],[793,1,11],[761,0,8],[535,1,10],[530,0,6],[530,6,0]]),
([w1,w3,w4,w0,w41,w2,w42],[[3,5],[12,3],[5,3],[15,3],[3,15],[3,5],[7,26,9],[14,1,9],[14,9],[9,0,14],[9,14],[13,1,7],[13,7],[7,0,13],[7,13],[11],[1,0],[513,1,504],[521,0,501],[521,569,717],[8]]),
([w1,w5,w9,w0,w41,w2],[[2,3,694,5],[507,19,3],[1,5,694,3],[507,15,3],[0,3,8,15],[503,511,27],[535,503],[535],[8,2,0,26],[535,1,511,7],[535,511,7],[6,7,0,14],[535,503],[0,1,6,5001,535],[8,753,0]]),
([w1,w5,w3,w4,w0,w42,w6],[[3,5],[3,5],[12,3],[5,3],[3,5],[5,3],[20],[22],[10,717],[521],[503,0],[7,9],[14,9],[9,14],[502,0],[13,7],[7,13],[503,0],[513,6],[1],[513,0,8]]),
([w1,w5,w3,w4,w0,w2,w95],[[3,5],[3,5],[12,3],[5,3],[3,15],[3,515],[2],[4],[10,1],[6,0],[],[7,9],[14,1,9],[9,0,14],[500,9,684],[13,1,7],[7,0,13],[503,7,711],[1,6,0],[11],[8]]),
([w63,w1,w5,w3,w4,w0,w2],[[15,3],[521,569,635],[14,9],[13,7],[10,1],[0],[3,5],[3,5],[12,3],[5,3],[3,15],[2],[4],[10,1],[8,501,569],[7,9],[14,1,9],[9,14],[13,1,7],[7,8,17],[1,10]]),
([w144,w1,w3,w4,w0,w2],[[504],[2,591,9,502],[4,591,7,503],[1,538,583,591],[0,508,6,501],[2,23,9,15],[4,15,7,23],[1,15,583,591],[0,752,8,15],[7,9,4,2],[591,1,504],[8,2,0,14],[591,1,504],[17,4,0,13],[0,1,6,504,591]]),
([w22,w1,w3,w4,w0,w2],[[5,507,3],[503],[503,500],[1,516,11,504],[0,508,8,501],[502,552,5,505],[503,552,3,500],[1,5,11,3],[0,3,8,15],[503,500],[11,550,1,505,502],[8,547,0,505,502],[16,550,1,500,503],[17,547,0,500,503],[0,1,6,10]]),
([w22,w1,w3,w0,w2],[[509,5,3],[500,503],[550,1,528,11],[547,0,510,8],[502,24,27],[550,1,552,3,528],[547,0,552,15,510],[550,11,502,27,1],[547,8,502,30,0],[547,0,510,6]]),
([w18,w1,w5,w9,w0,w2],[[500],[2,532,507],[532],[1,535,11,511],[0,530,8,506],[2,19,18,532,507],[532,500],[1,565,11,19],[0,581,8,19],[507,500,27],[11,18,1,2],[8,2,0,20],[10,565,1,500,511],[6,581,0,500,506],[0,1,6,10]]),
([w18,w1,w5,w0,w2],[[532,500],[532,507,2],[565,1,11,7,5001],[581,0,5001,8,14],[532,19,507,2],[565,1,532,19],[581,0,532,19],[565,11,507,2,1],[581,8,507,20,2],[581,0,6,10,565]]),
([w22,w1,w5,w9,w0,w2],[[5,507,3],[],[],[1,535,11,511],[0,530,8,506],[503,552,5,507],[507,19,3],[1,5,11,3],[0,3,8,15],[],[11,550,1,511],[8,547,0,506],[10,550,1,500,511],[6,547,0,500,506],[0,1,6,10]]),
([w22,w1,w5,w0,w2],[[507,5,3],[503,500],[550,1,11,7,5001],[547,0,5001,8,14],[503,24,27],[550,1,552,3,507],[547,0,552,15,507],[550,11,503,27,1],[547,8,503,30,0],[547,0,6,10,550]]),
([w22,w1,w9,w0,w2],[[5,2,552,3],[503],[550,1,511,11],[547,0,506,8],[500,27,24],[550,1,552,3,511],[547,0,552,15,506],[550,10,500,27],[547,6,500,30],[547,0,506,6]]),
([w1,w5,w9,w0,w2,w6],[[2,3,18,5],[19,7,3,506],[535,10,5001,3],[530,6,15],[5,532,3],[506,24],[10,18,5001,2,535],[6,2,20,530],[503,18,2],[10,14,542,7],[6,7,542,14],[506,7],[530,535],[530],[530,535]]),
([w8,w1,w5,w3,w4,w0,w2],[[3],[503],[502,9,505],[503,7,500],[1,10],[0,6],[5,609],[5,9],[5000,5,7],[5,10,1],[5,6,0],[2],[4],[10,1],[6,0],[7,9],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w1,w148,w3,w4,w0,w2,w6],[[3,609],[3,5],[12,3],[5,3],[3,15],[5,3],[2],[4],[10,508,516],[6,516,508],[],[7,18],[14,9],[9,14],[21,9],[13,7],[7,13],[18,7],[749,10],[11],[8]]),
([w29,w1,w5,w3,w4,w0,w2],[[5,3],[501],[500,9,684],[503,7,711],[1,10],[0,6],[3,5],[3,5],[12,3],[5,3],[3,15],[21],[18],[10,1],[6,0],[7,9],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w29,w1,w3,w4,w0,w2,w6],[[5,3],[2,21,9],[4,18,7],[646,10],[508,6,719],[503],[3,5],[12,3],[5,3],[3,15],[5,3],[7,18],[14,9],[9,14],[21,9],[13,7],[7,13],[18,7],[646,10],[1],[0]]),
([w29,w1,w3,w4,w0,w2],[[5,3,517],[21,500,9,519,604],[18,503,7,570,544],[1,646,10,719],[0,646,6],[3,9,5,5000],[5000,12,7,3],[1,5,10,3],[0,3,6,15],[7,9,18,21],[10,14,1,9],[6,9,0,14],[10,13,1,7],[6,7,0,13],[0,1,6,10]]),
([w1,w5,w20,w4,w0,w2,w6],[[3,5],[3,12],[12,3],[5,3],[3,15],[5,3],[9,501,2],[4],[10,504,21],[6,501,21],[21,501],[7,506,9],[14,9],[9,14],[684],[13,7],[7,13],[7],[747,10],[11],[8]]),
([w12,w1,w5,w3,w0,w2,w6],[[3,12],[4],[7,9,506],[13,7],[7,13],[756],[3,5],[3,5],[5,3],[3,15],[5,3],[2],[10,504,18],[6,501,18],[18,501],[14,9],[9,14],[9],[703,10],[1],[0]]),
([w12,w1,w5,w3,w0,w2],[[3,500,7,5000,12],[500,4],[500,505,7],[1,13,10,7],[0,7,6,13],[3,18,5],[3,9,5,5000],[1,5,11,3],[0,3,8,15],[500],[11,18,1,790],[8,18,0,703],[11,14,1,9],[8,9,0,14],[0,1,6,10]]),
([w18,w1,w3,w4,w0,w92,w2],[[3],[2,21],[4,18],[545,504],[545],[0,8],[2,21],[4,18],[545,11,19],[545,19],[0,8],[2,4],[11,2,16],[20,2],[2,0,8],[16,4,11],[22,4],[4,0,17],[1],[0,6],[0,8]]),
([w61,w18,w1,w3,w4,w0,w2],[[558],[506],[2,21],[4,18],[1,11],[8],[15],[2,21],[4,18],[1,11],[0,501,558],[2,21],[4,18],[1,11],[0,6],[2,4],[11,2,1],[2,0,6],[16,4,1],[4,0,6],[1,6,0]]),
([w18,w1,w3,w4,w0,w2,w6],[[3],[2,21],[4,18],[10,504,516],[6,501,508],[501],[2,21],[4,18],[545,10,19],[558,6,19],[19,520],[2,4],[10,2,20],[2,20],[21,2],[10,4,18],[4,22],[18,4],[558,10],[1],[0]]),
([w81,w1,w3,w4,w0,w2],[[504],[2,524,9,669,505],[4,555,7,669,500],[1,538,11,545],[0,508,8,501],[2,505,9],[4,500,7],[1,545,11],[0,617,8,669,518],[7,9,4,2],[11,20,1,2],[8,2,0,20],[16,18,1,4],[17,4,0,22],[0,1,6,504,545]]),
([w81,w3,w4,w0,w2],[[505,2,9],[500,4,7],[545,11,1],[617,0,518,8],[500,7,4],[545,1,11],[617,8,505,20],[545,1,16],[617,17,500,22],[617,0,545,504]]),
([w107,w1,w3,w4,w0],[[501,8,0],[501,0,8],[501,0,17],[574,1,10],[505,2,9],[500,4,7],[574,11,1],[500,7,4],[574,1,11],[574,1,16]]),
([w8,w1,w3,w4,w9,w0,w2],[[3],[2,505,502],[4,500,503],[500],[1,10],[0,6],[2,5,21],[4,5,18],[5,722],[5,10,1],[5,6,0],[2,4],[9],[10,2,1],[2,0,6],[7],[10,4,1],[4,0,6],[10,1],[6,0],[1,6,0]]),
([w1,w3,w4,w30,w0,w2,w6],[[2,5,3],[4,3,12],[5,3],[5,3],[3,15],[5,3],[2,4],[21,2],[10,2,20],[2,20],[21,2],[18,4],[10,4,18],[4,22],[18,4],[10,508,516],[6,516,508],[500],[599,10],[599],[636]]),
([w1,w3,w4,w30,w0,w2],[[2,3,21,5],[4,12,18,3],[5,517,3],[636,10,5001,3],[599,6,15],[510,506],[543,21,503,2,548],[10,20,578,2],[6,2,578,20],[615,18,500,4,603],[10,18,542,4],[6,4,542,22],[10,599,636],[6,599,636],[599,6,636]]),
([w55,w1,w3,w4,w0,w2,w6],[[5],[2,9],[4,7,18],[516,10,504],[508,6,501],[501,507],[2,9],[4,3,18],[23,3],[3,6,23],[3,554],[9,2],[14,2],[2,14],[509,2,505],[10,4,18],[4,22],[18,4],[602,10],[1],[0]]),
([w1,w3,w48,w4,w0,w2,w6],[[3,5],[3,12],[4,3,12],[5,3],[3,15],[5,3],[21,9],[9,4,24],[14,9],[9,14],[21,9],[7,18,4],[626,10],[508,6,693],[503],[10,4,18],[4,22],[18,4],[626,10],[11],[8]]),
([w1,w3,w48,w4,w0,w2],[[3,9,5,510],[3,517,12,5000],[4,12,18,3],[693,11,5001,3],[626,8,15],[543,21,500,9,548],[510,9,21],[11,14,578,9],[8,9,578,14],[18,503,4,570,544],[11,626,10,693],[8,626,6],[10,18,11,4],[6,4,8,22],[8,11,6,10]]),
([w11,w8,w1,w3,w4,w0,w2],[[500,5000],[5,727,5000],[9],[4],[1,504,801],[0,501,766],[3],[2,505,502],[503,7,500],[1,10],[0,6],[2,5,21],[5,7],[5,10,1],[5,6,0],[7,2,24],[10,2,1],[2,0,6],[13,1,7],[7,0,13],[1,6,0]]),
([w11,w1,w3,w40,w0,w2,w6],[[3,12],[9],[4],[10,504,18],[6,501,18],[18,501],[2,5,3],[5,3],[5,3],[3,15],[5,3],[7,2,24],[10,2,20],[2,20],[24,2],[13,7],[7,13],[775],[624,10],[16],[17]]),
([w11,w1,w3,w40,w0,w2],[[3,506,18,507,12],[503],[506,503,4],[10,18,16,662],[6,18,17,624],[2,3,24,5],[503,7,507,3],[662,16,507,3],[624,17,507,15],[7,24,505,2],[10,20,16,2],[6,2,17,20],[16,13,624,662],[17,7,662,624],[17,16,6,10]]),
([w52,w1,w3,w4,w0,w2,w24],[[3,5,12],[2],[13,22],[11,1],[8,0],[821,527],[3,12],[12,3],[1,3,11],[3,8,0],[12,3],[14,22,13],[11,1],[8,0],[502,14,5002],[16,1],[34,13,0],[4],[1,10],[16,1],[6]]),
([w15,w1,w3,w88,w4,w0,w2],[[3],[2,9],[812,500],[13,511,503],[1,16],[0,17],[2,9],[23,522,5001],[5000,13,23],[1,16],[0,8],[9,2],[9,2],[36,2,1],[2,0,8],[4],[16,1],[8,0],[16,1],[17,0],[1,6,0]]),
([w25,w15,w1,w3,w4,w0,w2],[[577,503],[23,522,5002],[2,9],[4],[1,16],[0,17],[3],[2,9],[13,500],[1,16],[0,17],[2,9],[13,23],[1,16],[0,8],[9,2],[20,2],[2,0,8],[16,1],[17,0],[1,6,0]]),
([w53,w23,w1,w3,w4,w0,w2],[[505],[5002],[9],[4,572,697],[1,504,572],[0,5000,683],[3],[2,502],[4,7],[1,11],[0,8],[2,15,14],[4,7],[1,11],[0,15,8],[7,2,4],[11,2,1],[2,0,8],[22,4],[4,0,17],[1,6,0]]),
([w15,w1,w3,w4,w89,w0,w2],[[3],[2,9],[5000,500,7],[503],[1,16],[0,17],[2,9],[5000,7,23],[504,23,665],[1,16],[0,8],[7,2,9],[522,2,667],[20,2],[2,0,8],[4],[16,1],[7,0,17],[512,1,504],[533,0,5000],[1,6,0]]),
([w67,w15,w1,w3,w4,w0,w2],[[503],[5002],[2,9],[7],[1,16],[0,17],[3],[2,9],[4,500],[1,16],[0,17],[2,9],[4,13],[1,16],[0,8],[9,2],[20,2],[2,0,8],[16,4,1],[4,0,17],[1,6,0]]),
([w52,w39,w1,w3,w4,w0,w2],[[505],[501,12,770],[2],[13,4],[11,1],[8,0],[3],[502,14,5002],[4,13],[1,11],[0,8],[12,14],[4,13],[1,12,11],[12,8,0],[14,4,13],[11,1],[8,0],[16,4,1],[4,0,13],[1,10]]),
([w15,w1,w3,w4,w0,w2,w182],[[15],[2,9],[4,7],[1,16],[533,501],[533],[2,9],[4,7],[1,16],[533,17,23],[533,23],[7,2,4],[20,2],[2,17,6],[2,9],[16,4,1],[4,13],[4,7],[1,6,17],[1,16],[0]]),
([w62,w15,w1,w3,w4,w0,w2],[[533],[518],[2,9],[4,7],[1,16],[17],[15],[2,9],[4,7],[1,16],[0,501,533],[2,9],[4,7],[1,16],[0,8],[7,2,4],[20,2],[2,0,8],[16,4,1],[4,0,13],[1,0]]),
([w15,w1,w3,w4,w0,w2,w24],[[3],[2,9],[13,500,503],[1,16],[0,501,508],[501,5002],[2,9],[22,13],[1,16],[0,8],[23,522],[9,2],[20,2],[2,0,8],[9,2],[16,1],[34,13,0],[4],[1,0],[16,1],[17]]),
([w19,w23,w1,w3,w4,w0,w2],[[501,510],[15,566,5002],[2],[7,4],[11,1],[0],[3],[14,505,502],[4,7],[1,11],[508,8,501],[20,15,14],[4,7],[1,11],[683,15],[7,4],[11,1],[8,14,32],[22,4],[4,8,6],[1,6,8]]),
([w15,w1,w3,w4,w2,w6],[[504],[2,10,9,516],[4,10,7,542],[533,6,10],[1,538,16,10,707],[2,23,9,670,578],[4,5000,7,23,670],[533,6,670,23],[1,504,16],[7,9,4,2],[6,2,578,20],[832,504,509,1],[6,4,13,533],[16,18,1,4],[533,512]]),
([w70,w1,w3,w4,w0,w2,w26],[[3],[20,14],[4,7],[1,11],[0,17],[500,589,762,724],[20,5,14],[4,5,7],[5,11,1],[5,17,0],[5,724],[7,4],[11,1],[38,14,0],[2],[16,4,1],[4,0,17],[7,4],[1,10],[11,1],[6]]),
([w54,w1,w3,w4,w0,w2,w24],[[5],[2,9],[13,647,826],[1,16],[0,501,508],[502,647,539,673],[2,9],[19,3],[1,3,11],[3,8,0],[3,673],[9,2],[11,2,1],[2,0,8],[9,2],[16,1],[34,13,0],[4],[1,10],[16,1],[17]]),
([w54,w1,w3,w4,w0,w2],[[505],[2,524,9,673,501],[4,515,18,647,539,594],[1,516,16,504],[0,773,17],[2,3,9,673,505],[4,19,13,3],[1,23,11,3],[0,3,8,19],[13,9,4,2],[11,20,1,2],[8,2,0,20],[16,13,1,4],[17,4,0,13],[0,1,528,10]]),
([w1,w3,w4,w16,w24,w6],[[2,3,9,5],[22,12,13,3],[23,10,3,679],[5002,12,6,3,563],[1,5,8,3],[13,9,22,2],[604,638],[6,9,563,833],[8,563,1],[10,13,679,831],[519],[16,563,1],[679,563],[8,508,1,10],[16,516,1,6]]),
([w1,w3,w4,w0,w93,w2],[[2,3,9,5],[22,12,13,3],[1,5,16,3],[12,517,3,5001],[0,3,8,15],[13,9,22,2],[607,1,518],[521,9,516,2,525],[8,2,0,26],[16,13,1,33],[648,666,22],[648,0,514],[615,16,607,1],[0,1,607,648],[8,648,0]]),
([w46,w1,w3,w4,w0,w2,w26],[[3],[20,14],[4,7],[1,16],[0,17],[511,501,507],[20,5,14],[4,5,7],[5,16,1],[5,17,0],[5,818],[7,4],[14,1,10],[38,14,0],[2],[16,4,1],[4,0,17],[7,4],[1,10],[794,1,504],[8]]),
([w1,w20,w4,w0,w26],[[502,14,0],[509,12,3],[656,11,509,3],[501,509,3],[502,0,14],[543,656],[501,502,2],[656,11,10],[501,6,8],[543,656,10,11]]),
([w33,w1,w3,w4,w0,w2],[[501],[2,524,9,671,505],[4,503,7,500],[1,538,16,606],[0,533,17],[2,505,9],[4,5000,7,671],[1,606,16],[0,533,17],[7,9,4,2],[10,14,1,2],[6,2,0,14],[16,13,1,4],[17,4,0,13],[0,1,6,10]]),
([w33,w3,w4,w0,w2],[[505,2,9],[5000,4,12,7,3],[606,16,1],[533,17,0],[505,9,2],[606,1,10],[533,0,6],[606,1,16],[533,0,17],[533,6,0]]),
([w1,w155,w4,w0,w2],[[502,9,2],[500,4,7],[607,11,1],[560,8,0],[500,7,4],[607,1,11],[560,0,8],[607,1,10],[560,0,6],[560,6,0]]),
([w120,w1,w3,w0,w2],[[500,7,4],[500,4,7],[687,16,1],[559,17,0],[505,2,9],[687,11,1],[559,8,0],[687,1,11],[559,0,8],[559,6,0]]),
([w19,w46,w1,w3,w4,w0,w2],[[501,510],[23,5],[2],[7,4],[10,1],[0],[3],[20,14],[4,7],[1,16],[8,6],[20,5,14],[4,5,7],[5,16,1],[5,8,23],[7,4],[14,1,10],[8,14,32],[16,4,1],[4,8,6],[1,6,8]]),
([w137,w1,w3,w4,w0,w2],[[505],[2,524,21,677,501],[4,555,18,520,529,771],[1,516,11,504],[0,704,17],[2,19,21,677,505],[4,19,13,23],[1,23,11,19],[0,704,17],[13,680,4,2],[11,20,1,2],[6,2,0,20],[16,13,1,4],[17,4,0,13],[0,1,6,10]]),
([w51,w1,w3,w4,w0,w2,w6],[[3,5],[2],[7,4],[10,519,516],[6,556,508],[822,519],[3,5],[4,3,7],[5,3],[3,6,19],[5,3],[7,4],[14,9],[9,14],[502,9,5000],[13,4],[4,13],[18,4],[744,10],[1],[0]]),
([w8,w1,w20,w3,w4,w0,w2],[[3],[696,505],[21,510,502],[4,7],[682,11],[682,6,8],[5,526,5000],[5,21],[4,5,7],[5,10,504],[5,6,501],[2],[7,4],[10,538,1],[6,551,0],[7,4],[10,504,21],[6,501,21],[13,4],[4,13],[682,6,10]]),
([w12,w8,w1,w3,w4,w0,w2],[[567,503],[5,526,5000],[2,9],[4],[1,10],[0,6],[3],[2,9],[18,500],[1,10],[0,6],[2,5,9],[5,18],[5,10,1],[5,6,0],[9,2],[14,2],[2,0,14],[10,1],[6,0],[1,6,0]]),
([w44,w8,w1,w3,w4,w0,w2],[[505],[5000],[9],[4,5000],[1,538,551],[0,551,538],[3],[2,502],[4,7],[1,10],[0,6],[2,5,21],[4,5,7],[5,10,1],[5,6,0],[7,2,4],[10,2,1],[2,0,6],[13,4],[4,0,13],[1,6,0]]),
([w8,w1,w3,w58,w4,w0,w2],[[12],[505,9],[502],[4,7],[1,10],[0,6],[5,9],[501,5,706],[4,5,7],[5,10,1],[5,6,0],[2],[7,4],[14,1,9],[9,0,14],[5000,4],[551,1,768],[538,0,803],[13,4],[4,0,13],[1,6,0]]),
([w68,w8,w1,w3,w4,w0,w2],[[503],[5000],[2,9],[7],[1,10],[0,6],[3],[2,9],[4,500],[1,10],[0,6],[2,5,9],[4,5,18],[5,10,1],[5,6,0],[9,2],[14,2],[2,0,14],[10,4,1],[4,0,6],[1,6,0]]),
([w51,w8,w1,w3,w4,w0,w2],[[505],[501,5,706],[2],[7,4],[10,1],[6,0],[3],[502,9,5000],[4,7],[1,10],[0,6],[5,9],[4,5,7],[5,10,1],[5,6,0],[7,4],[14,1,9],[9,0,14],[13,4],[4,0,13],[1,6,0]]),
([w69,w1,w3,w4,w0,w2,w6],[[5],[2,9],[4,7,18],[516,10,571],[508,6,523],[500,564,571,725],[2,9],[4,3,18],[23,3],[3,6,23],[3,725],[9,2],[14,2],[2,14],[21,2],[10,4,18],[4,22],[18,4],[757,10],[1],[0]]),
([w71,w1,w3,w4,w0,w2,w6],[[3,5],[9],[4,7,18],[10,519,516],[6,556,508],[500,519,548,506],[2,5,3],[12,3],[5,3],[3,15],[5,3],[7,2,18],[10,2,20],[2,20],[502,2],[13,7],[7,13],[18,7],[758,10],[11],[8]]),
([w1,w20,w3,w40,w4,w0,w2],[[3,12],[3,5],[5,3],[12,3],[5,3],[3,15],[2],[503,506],[18,506,503],[10,702,16],[6,788,17],[21,510,502],[18,24],[10,504,21],[6,501,21],[4],[10,543,11],[6,553,8],[10,504,18],[6,501,18],[702,6,10]]),
([w12,w1,w20,w3,w4,w0,w2],[[3,12],[500,510,503],[21,510,502],[4],[11,10],[8,6],[3,12],[3,5],[12,3],[5,3],[3,15],[2],[18,500,5000],[11,754,1],[8,789,0],[18,24],[11,504,21],[8,501,21],[10,11],[6,8],[11,6,8]]),
([w45,w1,w3,w4,w0,w2,w6],[[5],[2,21],[4,18],[10,564,516],[6,791,508],[502,564,571,674],[2,21],[4,3,7],[23,3],[3,6,19],[3,674],[7,2,4],[10,2,20],[2,20],[21,2],[13,4],[4,13],[18,4],[710,10],[1],[0]]),
([w1,w149,w3,w4,w0,w2,w6],[[3,5],[3,5],[12,3],[5,3],[3,15],[5,3],[2],[7,18],[10,519,516],[6,556,508],[503,519,548],[7,18],[14,9],[9,14],[502,9,5000],[13,7],[7,13],[18,7],[776,10],[1],[0]]),
([w12,w36,w1,w3,w4,w0,w2],[[500,503],[3,12],[21,505,5000],[4],[1,10],[0,6],[5,3],[2],[18,500],[1,10],[0,6],[3,5],[12,3],[5,3],[3,15],[18,24],[10,1],[6,0],[10,1],[6,0],[1,6,0]]),
([w45,w1,w3,w4,w0,w2],[[505],[2,524,21,674,501],[4,503,18,500],[1,805,16],[0,710,17],[2,3,21,674,505],[4,19,7,3],[1,23,16,3],[0,3,17,19],[7,4,2,505],[10,20,1,2],[6,2,0,20],[16,13,1,4],[17,4,0,13],[0,1,6,10]])]
noncomputable def s7_D5 : List StD := [
([w133,w1,w3,w4,w0,w2],[[5,3],[21,2],[18,4],[699,1],[508,6,0],[2,5,3],[4,3,12],[5,3],[3,15],[7,2,4],[14,2],[2,14],[13,4],[4,13],[699,6,10]]),
([w38,w8,w3,w4,w0,w2],[[3,501,5],[21],[18],[5,504],[5,501],[2,12,3],[4,3,12],[1,3,15],[3,15],[7,2,4],[14,2],[2,0,14],[13,4],[4,0,13],[1,6,0]]),
([w12,w38,w1,w3,w0,w2],[[],[3,12],[2,4,7],[1,4,16],[4,13],[5],[24],[1,504,18],[0,501,18],[2,12,3],[1,3,15],[3,15],[11,2,1],[2,0,8],[1,6,0]]),
([w1,w3,w50,w0,w31,w24],[[2,25,3],[19,3],[1,3,11],[3,8,5],[56,3,17],[13,2,14],[11,2,1],[2,0,8],[55,2,17],[13,1,10],[34,13,0],[524,17,4],[1,16],[16,1],[502,0,17]]),
([w7,w23,w3,w50,w0,w2],[[3,18],[21],[15],[1,42,780],[0,17],[2,18,3],[4,3,7],[1,3,11],[3,8,0],[7,2,4],[11,2,1],[2,0,8],[22,4],[4,0,6],[1,6,0]]),
([w37,w1,w3,w4,w0,w2],[[3,23,12],[21,2],[7,13,4],[11,1],[8,0],[2,12,9],[4,13],[1,12,15],[12,15],[9,2],[11,2,1],[2,0,8],[16,4,1],[4,0,17],[1,6,0]]),
([w106,w10,w1,w3,w4,w0],[[0,8],[0,12,15],[8,2,0],[17,4,0],[0,1,6],[3],[2,21],[7],[1,11],[2,12,9],[28,4,12],[1,12,15],[9,2],[11,2,1],[16,4,1]]),
([w17,w1,w4,w0,w181,w26],[[19,12],[14,4,13],[11,1],[38,14,0],[2],[4,13],[1,12,15],[12,15],[51,12,8],[16,4,1],[4,0,7],[503,4,8],[1,11],[11,1],[503,0,8]]),
([w72,w78,w1,w3,w0,w2],[[4],[3,12],[2,9],[1,16],[0,17],[5,12,3],[9,2],[16,1],[17,0],[2,12,3],[1,3,11],[3,8,0],[11,2,1],[2,0,8],[1,6,0]]),
([w17,w10,w15,w4,w0,w2],[[721],[2,12,9],[9,2],[20,2],[2,0,8],[12,21],[7],[1,39,23],[0,8],[4,21,12],[1,12,15],[12,15],[16,4,1],[4,0,17],[1,6,0]]),
([w140,w1,w3,w0,w21,w2],[[3,12],[2,4,7],[1,4,31],[18],[4,6,0],[2,12,3],[1,3,15],[15,3],[3,15],[11,2,1],[14,2],[2,0,8],[50],[1,6,0],[17,0]]),
([w17,w1,w4,w0,w26,w6],[[3,5,12],[7,4],[14,26],[2],[502,0],[4,3,12],[15,3],[3,12],[0,3,17],[13,4],[7,4],[17,4,0],[21,6],[1],[21,0,8]]),
([w17,w1,w4,w0,w2,w60],[[2,5,3],[7,2,4],[14,2],[2,0,14],[5000],[4,3,12],[1,3,15],[3,15],[3,21],[16,4,1],[4,0,17],[503,4,24],[1,6,0],[11],[8]]),
([w43,w17,w1,w4,w0,w2],[[14,2],[15,3],[13,4],[10,1],[0],[2,5,3],[7,2,4],[14,2],[2,14],[4,3,12],[1,3,15],[3,15],[16,4,1],[4,8,13],[1,10]]),
([w25,w78,w1,w3,w0,w2],[[4],[3,12],[2,9],[1,16],[0,17],[5,12,3],[9,2],[16,1],[17,0],[2,12,3],[1,3,15],[3,15],[11,2,1],[2,0,8],[1,6,0]]),
([w141,w1,w3,w4,w0,w2],[[3,12],[2,9],[4,18,503],[1,10],[0,6],[2,5,3],[12,3],[5,3],[3,15],[9,2],[11,2,1],[2,0,8],[10,1],[6,0],[1,6,0]]),
([w17,w8,w3,w4,w0,w2],[[3,12],[2],[7,5,4],[5,1,10],[5,0,6],[3,12],[4,3,12],[1,3,15],[3,15],[7,4],[10,1],[6,0],[13,4],[4,0,13],[1,6,0]]),
([w12,w17,w1,w3,w0,w2],[[7,4],[3,12],[7,4],[1,4,16],[4,13],[3,5,12],[2],[11,1],[8,0],[3,12],[1,3,15],[3,15],[11,1],[8,0],[1,6,0]]),
([w1,w3,w4,w35,w31,w6],[[2,25,3],[4,3,7],[23,3],[3,6,12],[3,16],[7,2,4],[10,2,14],[2,20],[57,2,16],[13,4],[4,13],[16,4,18],[524,6,10],[524,16,1],[512,16,0]]),
([w7,w23,w3,w4,w35,w2],[[3,16],[9],[4,42,44],[15],[0,17],[2,16,3],[4,3,7],[1,3,11],[3,8,0],[7,2,4],[11,2,1],[2,0,8],[22,4],[4,0,17],[1,17,0]]),
([w7,w8,w3,w4,w0,w31],[[3,17],[14],[4,18],[1,781],[5],[2,17,3],[4,3,7],[1,3,11],[3,17],[7,2,4],[10,2,1],[2,0,6],[13,4],[4,0,13],[1,6,0]]),
([w27,w1,w3,w4,w0,w2],[[3,5,12],[21,2],[7,18,4],[11,10],[8,6],[2,5,9],[4,5,12],[5,12],[5,15],[9,2],[11,2,14],[2,14],[10,4,11],[4,8,6],[11,6,8]]),
([w119,w7,w1,w3,w0,w2],[[4,18],[3,7,4],[2,4,7],[1,4,16],[4,17,0],[5],[9],[1,16],[0,17],[25,2,3],[1,3,11],[3,8,0],[11,2,1],[2,0,8],[1,6,0]]),
([w27,w1,w5,w3,w0,w2],[[3,5,12],[7,4,18],[7,9,505],[11,7,1],[7,13],[4,5,12],[19,5],[5,12],[5,15],[2],[11,4,18],[4,22],[11,9,14],[9,14],[11,6,8]]),
([w7,w8,w5,w4,w0,w2],[[3,9,5],[2,5,9],[7,5,9],[5,9],[5,14],[2,3],[19,3],[1,3,11],[3,6,0],[4],[10,2,1],[2,0,6],[13,1,7],[7,0,13],[1,6,0]]),
([w29,w7,w1,w4,w0,w2],[[2,9,21],[2,3,517],[4,2,7],[1,2,11],[2,6,0],[5],[7,18],[1,9,14],[0,14,9],[19,3],[1,3,10],[3,6,0],[13,1,7],[7,0,13],[1,6,0]]),
([w12,w7,w1,w5,w0,w2],[[7,9,500],[3,7,19],[4],[1,7,16],[0,13,7],[5],[2,18],[1,9,14],[0,14,9],[2,18],[1,3,11],[3,8,0],[11,2,1],[2,0,8],[1,6,0]]),
([w7,w1,w48,w4,w0,w2],[[5],[2,9,21],[4,18],[11,9,14],[9,14],[2,19,3],[4,3,18],[23,3],[3,8,19],[7,2,4],[11,2,1],[2,6,0],[10,4,11],[4,8,6],[11,6,8]]),
([w11,w27,w1,w3,w0,w2],[[7,4,18],[5,12],[9],[11,4,18],[4,22],[3,5,12],[7,2,24],[11,7,1],[7,13],[2,5,19],[5,12],[5,15],[11,2,20],[2,20],[11,6,8]]),
([w11,w10,w8,w3,w0,w2],[[18],[4,12,19],[9],[1,4,22],[4,22],[5,7],[2,5,7],[5,7],[5,13],[2,12,19],[1,12,15],[12,15],[10,2,1],[2,0,6],[1,6,0]]),
([w37,w1,w3,w4,w2,w6],[[3,10,12],[10,2,14],[7,13,4],[508,6,10],[11,1],[2,12,9],[4,13],[12,15],[1,12,11],[9,2],[2,26],[11,2,1],[4,13],[16,4,1],[0]]),
([w7,w23,w47,w4,w0,w2],[[3,504,5],[2,566],[4,53,15],[1,54,15],[0,15,17],[2,25,3],[4,3,7],[1,3,11],[3,8,0],[7,2,4],[11,2,1],[2,0,8],[31,4,1],[4,0,17],[1,6,0]]),
([w25,w10,w15,w3,w0,w2],[[7],[4,12,28],[2,4,9],[1,4,16],[4,17,0],[12,504,3],[2,505,13],[1,39,13],[0,8],[2,12,9],[1,12,15],[12,15],[20,2],[2,0,8],[1,6,0]]),
([w7,w23,w87,w4,w0,w2],[[15,9],[14],[4,21,15],[1,9,15],[0,15,9],[3],[4,7],[1,11],[0,8],[566,2],[20,2],[2,0,20],[22,4],[4,0,17],[1,6,0]]),
([w52,w7,w39,w4,w0,w2],[[2,12,9],[25],[13,2,4],[11,2,1],[2,0,8],[3,14,12],[4,21,12],[1,12,14],[12,14],[4,3,7],[1,3,11],[3,8,0],[16,4,1],[4,0,13],[1,10]]),
([w7,w23,w3,w4,w2,w6],[[3,504,5],[9],[4,542,15],[6,15,52],[1,15,5000],[2,25,3],[4,3,7],[3,6,10],[1,3,11],[7,2,4],[2,20],[11,2,1],[4,22],[507,4,1],[0]]),
([w7,w1,w146,w4,w0,w2],[[37],[14],[4,18],[1,9,16],[0,17],[2,3,25],[4,3,7],[1,3,11],[3,8,0],[4,2,7],[1,2,11],[2,8,0],[16,4,1],[4,0,17],[1,6,0]]),
([w27,w1,w3,w4,w0,w26],[[3,5,12],[502,0],[7,0,4],[0,10,1],[8,0,6],[19,5],[4,5,12],[5,12],[5001,5,8],[14,4,20],[11,26,14],[2],[10,4,11],[6,4,8],[11,6,8]]),
([w132,w1,w3,w4,w0,w2],[[3,517,12],[21,2],[7,814],[11,1],[8,0],[2,12,9],[4,28,12],[1,12,15],[12,15],[9,2],[11,2,1],[2,0,8],[16,4,1],[4,0,17],[1,6,0]]),
([w7,w56,w3,w4,w0,w2],[[3,501,5],[9],[4,500,5000],[1,504,779],[0,501,700],[2,25,3],[4,3,7],[1,3,11],[3,8,0],[7,2,4],[11,2,1],[2,0,8],[13,4],[4,0,13],[1,6,0]]),
([w74,w1,w4,w0,w2,w6],[[2,5,3],[7,2,4],[14,2],[2,14],[21,2],[4,3,12],[5,3],[3,15],[5,3],[13,4],[4,13],[18,4],[741,10],[1],[0]]),
([w7,w8,w20,w4,w0,w2],[[3,501,5],[2,526],[4,5,18],[5,46,10],[5,48,6],[2,25,3],[4,3,7],[23,3],[3,6,8],[7,2,4],[10,2,1],[2,20],[13,4],[4,13],[734,6,10]]),
([w12,w10,w8,w3,w0,w2],[[7],[4,12,28],[2,4,9],[1,4,10],[4,6,0],[5,501],[2,5,24],[5,504],[5,501],[2,12,9],[1,12,15],[12,15],[14,2],[2,0,14],[1,6,0]]),
([w7,w8,w58,w4,w0,w2],[[5,9],[21],[4,5,9],[5,9],[5,14],[3],[4,7],[1,10],[0,6],[2,4],[20,2],[2,0,20],[13,4],[4,0,13],[1,6,0]]),
([w51,w7,w8,w4,w0,w2],[[2,5,9],[25],[7,2,4],[10,2,1],[2,0,6],[3,9,5],[4,5,9],[5,9],[5,14],[4,3,7],[1,3,11],[3,6,0],[13,4],[4,0,13],[1,6,0]]),
([w7,w1,w147,w4,w0,w2],[[49],[21],[4,18],[1,9,14],[0,14,9],[2,3,25],[4,3,7],[1,3,16],[3,17,0],[4,2,7],[1,2,11],[2,17,0],[16,4,1],[4,0,17],[1,6,0]]),
([w143,w1,w3,w4,w0,w2],[[3,12],[2,9],[4,501,18],[1,16],[0,17],[2,12,3],[12,3],[1,3,15],[3,15],[9,2],[11,2,1],[2,0,8],[16,1],[17,0],[1,6,0]]),
([w125,w1,w3,w4,w0,w2],[[5,12],[2,9],[4,18,7],[1,10],[0,6],[2,5,9],[12,5],[5,12],[5,15],[7,2,9],[14,2],[2,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w12,w1,w3,w160,w0,w2],[[5,12],[2,9],[4],[1,7,16],[0,13,7],[2,5,9],[3,5,12],[5,12],[5,15],[9,2],[11,2,1],[2,0,8],[11,1],[8,0],[1,6,0]]),
([w14,w29,w1,w3,w0,w2],[[4,7,18],[12],[7,9,18],[1,7,13],[0,13,7],[5,3],[2,4,9],[1,4,11],[4,6,0],[3,5],[5,3],[3,6,0],[14,1,9],[9,0,14],[1,6,0]]),
([w14,w36,w1,w5,w0,w2],[[500,7,9],[12],[18],[1,7,16],[0,17],[5,3],[2],[1,9,11],[0,14,9],[3,5],[5,3],[3,17,0],[16,4,1],[4,0,17],[1,6,0]]),
([w14,w33,w3,w4,w0,w2],[[3,501,12],[2,9],[7],[1,16],[0,17],[2,5,3],[4,3,29],[5,3],[3,17,0],[9,2],[14,2],[2,0,14],[16,4,1],[4,0,17],[1,6,0]]),
([w118,w1,w3,w4,w0,w2],[[23,12],[2,9],[4,13,7],[1,16],[0,17],[2,12,9],[12,7,23],[1,12,15],[12,15],[7,2,9],[20,2],[2,0,8],[16,1],[7,0,17],[1,6,0]]),
([w28,w3,w4,w0,w34,w2],[[2,12,3],[4,3,12],[15,3],[5,3,15],[3,15],[7,2,4],[11,2,14],[14,2],[2,0,14],[16,4,11],[13,5,4],[4,0,13],[1],[0,6],[5,8,0]]),
([w1,w5,w9,w0,w34,w2],[[2,18],[19,3],[15,3],[15,3],[3,15],[24],[11,2,18],[20,2],[2,0,6],[14,7],[14,7],[7,0,14],[1],[0,6],[0,8,6]]),
([w1,w150,w3,w4,w0,w2],[[3,5],[3,5],[12,3],[5,3],[3,15],[9,21],[7,18],[11,10,1],[8,6,0],[7,18],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w32,w28,w3,w4,w0,w2],[[3,503,5],[2,5,37],[4,5,29],[11],[8],[2,12,3],[4,3,12],[1,3,15],[3,15],[7,2,4],[14,2],[2,0,14],[13,4],[4,0,13],[1,6,0]]),
([w32,w1,w5,w9,w0,w2],[[5],[2,18],[7,500],[11],[8],[2,18],[19,3],[1,3,15],[3,15],[24],[10,2,1],[2,0,6],[14,1,7],[7,0,14],[1,6,0]]),
([w1,w3,w4,w90,w0,w2],[[2,12,3],[4,3,12],[5,3,19],[1,3,15],[3,15],[2,4],[21,2],[10,2,1],[2,0,6],[18,4],[10,4,1],[4,0,6],[10,1],[6,0],[1,6,0]]),
([w116,w1,w3,w4,w0,w2],[[3,12],[2,21],[4,7,18],[1,11,16],[0,8,17],[2,12,3],[12,3],[1,3,15],[3,15],[7,2,18],[10,2,1],[2,0,6],[16,1],[7,0,17],[1,6,0]]),
([w13,w28,w3,w4,w0,w6],[[5,6],[2,5,9],[4,5,7],[5,6],[5,8,0],[2,15,9],[4,7],[15,10,19],[0,15,35],[7,2,4],[14,2],[585,2,0],[13,4],[595,4,0],[1]]),
([w13,w1,w5,w9,w0,w6],[[3],[2,18],[14,7],[10,6,690],[0,8,690],[2,18],[19,15],[15,10,19],[0,15,35],[24],[10,2,18],[18,2],[14,7],[0,7],[1]]),
([w13,w1,w3,w4,w30,w0],[[3],[2,21],[4,18],[0,8,6],[10,6,800],[2,15,19],[4,18],[0,15,19],[15,10,19],[2,4],[21,2],[10,2,20],[18,4],[10,4,18],[0,508]]),
([w13,w1,w3,w48,w4,w0],[[3],[8,9,14],[0,17,8],[4,8,6],[8,11,6],[19,15],[0,15,23],[4,18],[15,11,19],[21,0,2],[9,4,24],[11,9,14],[7,0,4],[0,10,1],[10,4,11]]),
([w122,w1,w3,w4,w0,w2],[[3],[2,9],[4,7],[1,10],[0,6],[2,5,9],[4,5,7],[5,10,1],[5,6,0],[7,2,4],[14,2],[2,0,14],[13,4],[4,0,13],[1,6,0]]),
([w12,w28,w1,w3,w0,w2],[[4,7],[5,7,4],[2,4,7],[1,4,16],[4,13],[3],[2,9],[1,11],[0,8],[2,5,9],[5,11,1],[5,8,0],[11,2,1],[2,0,8],[1,6,0]]),
([w1,w3,w4,w41,w42,w6],[[3,5],[12,3],[15,3],[3,5],[5,3],[7,26,9],[14,9],[9,14],[502,1],[13,7],[7,13],[503,1],[521,6,10],[521,1,11],[513,1,8]]),
([w1,w5,w9,w0,w42,w6],[[3,5],[19,3],[5,3],[3,5],[5,3],[30],[10,26,20],[2],[503,0],[14,7],[7,14],[0,7],[718,6],[1],[718,8]]),
([w1,w5,w9,w0,w2,w95],[[2,5,3],[19,3],[5,3],[3,15],[3,694],[27],[10,2,1],[2,0,6],[18],[14,1,7],[7,0,14],[7,500],[1,6,0],[11],[8]]),
([w63,w1,w5,w9,w0,w2],[[15,3],[20,2],[14,7],[10,1],[0],[2,5,3],[19,3],[5,3],[3,15],[27],[10,2,1],[2,20],[14,1,7],[7,8,14],[1,10]]),
([w83,w5,w3,w4,w0,w2],[[3,5],[3,5],[12,3],[5,3],[3,15],[2],[4],[10,1],[6,0],[7,9],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w29,w1,w3,w4,w0,w2],[[5,3],[2,21,9],[4,18,7],[1,10],[0,6],[3,5],[12,3],[5,3],[3,15],[7,18],[14,1,9],[9,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w18,w1,w5,w0,w92,w2],[[3],[2,18],[565,7],[14],[0,8],[2,18],[565,11,19],[565,19],[0,8],[11,2,18],[20,2],[2,0,8],[1],[0,6],[0,8]]),
([w61,w18,w1,w5,w0,w2],[[7],[506],[2,18],[1,11],[8],[15],[2,18],[1,11],[0,14,32],[2,18],[1,11],[0,6],[11,2,1],[2,0,6],[1,6,0]]),
([w18,w1,w5,w0,w2,w6],[[3],[2,18],[14,7],[7,14],[7],[2,18],[565,10,19],[581,6,19],[19,532],[10,2,18],[2,20],[18,2],[581,10],[1],[0]]),
([w22,w1,w5,w0,w175,w2],[[5,3],[2],[550,7],[14],[0,8],[3,5],[5,3],[5,3],[3,15],[11,27,24],[24,27],[8,0],[1],[0,6],[0,8]]),
([w99,w22,w1,w5,w0,w2],[[7],[5,3],[547],[1,11],[8],[5,3],[20],[1,11],[0,14,32],[3,5],[5,3],[3,15],[11,1],[6,0],[1,6,0]]),
([w22,w1,w5,w0,w2,w6],[[5,3],[2],[14,7],[7,14],[7],[3,5],[5,3],[3,15],[5,3],[10,27,24],[6,30,24],[24,27],[547,10],[1],[0]]),
([w121,w22,w1,w9,w0,w2],[[18],[3],[552],[1,11],[0,8],[29,5,2],[552],[1,2,11],[2,8,0],[19,5],[5,11,1],[5,8,0],[10,1],[6,0],[1,6,0]]),
([w22,w135,w1,w9,w0,w2],[[18],[2,3,552],[552],[1,2,11],[2,8,0],[5],[27,24],[1,10],[0,6],[27,3,24],[1,3,15],[3,15],[10,1],[6,0],[1,6,0]]),
([w8,w1,w5,w9,w0,w2],[[3],[2,503],[7,500],[1,10],[0,6],[2,5,18],[5,7],[5,10,1],[5,6,0],[24],[10,2,1],[2,0,6],[14,1,7],[7,0,14],[1,6,0]]),
([w29,w1,w5,w9,w0,w2],[[5,3],[2],[7,500],[1,10],[0,6],[3,5],[19,3],[5,3],[3,15],[24],[10,1],[6,0],[14,1,7],[7,0,14],[1,6,0]]),
([w1,w5,w30,w0,w2,w6],[[2,5,3],[5,3],[5,3],[3,15],[5,3],[7,2,18],[10,2,18],[2,20],[18,2],[14,7],[7,14],[500],[588,10],[588],[605]]),
([w1,w5,w30,w0,w2],[[2,3,18,5],[5,7,3],[605,10,5001,3],[588,6,15],[7,18,2],[10,18,5001,2,605],[6,2,20,588],[10,14,588,605],[6,7,605,588],[588,6,605]]),
([w1,w3,w57,w4,w0,w2],[[5,9],[501,5,3],[5000,5,7],[5,10,1],[5,6,0],[500,9,2],[7,9],[14,1,9],[9,0,14],[503,7,4],[516,1,11],[508,0,8],[13,1,7],[7,0,13],[1,6,0]]),
([w123,w3,w4,w0,w2,w6],[[2,5,3],[4,3,12],[5,3],[3,15],[5,3],[7,2,4],[14,2],[2,14],[21,2],[13,4],[4,13],[18,4],[750,10],[1],[0]]),
([w134,w1,w3,w4,w0,w2],[[5],[2,21],[4,18],[1,11,516],[0,8,508],[2,12,3],[4,3,12],[1,3,15],[3,15],[7,2,4],[14,2],[2,0,14],[13,4],[4,0,13],[1,6,0]]),
([w1,w5,w20,w40,w0,w2],[[3,5],[3,12],[5,3],[5,3],[3,15],[9,501,2],[7,501,4],[10,45,18],[6,47,18],[7,506,9],[14,9],[9,14],[13,7],[7,13],[748,6,10]]),
([w12,w1,w5,w20,w0,w2],[[3,12],[4],[7,9,500],[11,7,13],[7,13],[3,5],[3,12],[5,3],[3,15],[9,501,2],[11,504,18],[8,501,18],[11,9,1],[9,14],[11,6,8]]),
([w12,w36,w1,w5,w0,w2],[[500,7,9],[3,12],[4],[1,7,16],[0,13,7],[5,3],[2],[1,9,11],[0,14,9],[3,5],[5,3],[3,15],[10,1],[6,0],[1,6,0]]),
([w45,w1,w5,w4,w0,w2],[[5],[2,21],[7,500,9],[1,9,14],[0,8,9],[2,21],[19,3],[1,3,16],[3,17,0],[4],[16,2,1],[2,0,17],[16,1],[7,0,17],[1,6,0]]),
([w1,w5,w3,w159,w0,w2],[[3,5],[3,5],[3,5],[5,3],[3,15],[27],[18],[11,4,1],[4,0,8],[7,9,500],[11,1],[9,0,8],[11,1],[7,0,8],[1,6,0]]),
([w79,w1,w3,w4,w0,w2],[[3],[2,503,9],[4,500,7],[1,508,11],[0,516,8],[2,5,19],[4,5,18],[5,10,1],[5,6,0],[2,4],[10,2,1],[2,0,6],[10,4,1],[4,0,6],[1,6,0]]),
([w77,w1,w3,w4,w0,w2],[[3,5,19],[9,21,2],[7,18,4],[11,10],[8,6],[2,5,19],[4,5,18],[5,11,19],[5,8,19],[2,4],[11,2,16],[2,17,8],[16,4,11],[4,8,17],[11,6,8]]),
([w18,w8,w3,w4,w0,w2],[[5,501],[2,5,9],[4,5,7],[5,504],[5,501],[2,25,19],[4,28,19],[1,10],[0,6],[2,4],[10,2,1],[2,0,6],[10,4,1],[4,0,6],[1,6,0]]),
([w128,w1,w3,w4,w0,w2],[[3,19,5],[9,2],[7,4],[11,10,1],[8,6,0],[2,5,9],[4,5,7],[5,10,1],[5,6,0],[7,2,4],[14,2],[2,0,14],[13,4],[4,0,13],[1,6,0]]),
([w66,w1,w3,w4,w0,w2],[[5],[2,9,21],[4,7,18],[1,11,10],[0,8,6],[2,12,3],[4,3,12],[1,3,15],[3,15],[2,4],[10,2,1],[2,0,6],[10,4,1],[4,0,6],[1,6,0]]),
([w139,w1,w3,w4,w0,w2],[[12],[2,9],[4,7,503],[1,10],[0,6],[2,5,3],[4,3,18],[5,3],[3,8,0],[9,2],[11,2,1],[2,0,8],[10,4,1],[4,0,6],[1,6,0]]),
([w55,w8,w3,w4,w0,w2],[[3,501,5],[2,5,9],[4,5,18],[5,10,1],[5,6,0],[2,9],[4,3,41],[1,3,11],[3,6,0],[9,2],[14,2],[2,0,14],[10,4,1],[4,0,6],[1,6,0]]),
([w113,w1,w3,w4,w0,w2],[[5],[2,21],[4,18],[1,11,16],[0,8,17],[2,21],[4,3,7],[1,3,16],[3,17,0],[7,2,4],[10,2,1],[2,0,6],[16,4,1],[4,0,17],[1,6,0]]),
([w1,w145,w3,w4,w0,w2],[[5,12],[2,5,9],[12,5],[5,12],[5,15],[2,9],[4,500,7],[1,16],[0,17],[7,2,9],[14,2],[2,0,14],[16,1],[7,0,17],[1,6,0]]),
([w25,w76,w1,w3,w0,w2],[[4],[23,12],[2,9],[1,7,16],[0,17],[3,12,23],[9,2],[11,16,1],[17,0],[2,12,9],[1,12,15],[12,15],[20,2],[2,0,8],[1,6,0]]),
([w70,w82,w3,w4,w0,w2],[[3,508,5],[2,14],[4,3,7],[1,3,11],[3,17,0],[2,5,9],[4,5,29],[5,16,1],[5,17,0],[7,2,4],[11,2,1],[2,0,14],[16,4,1],[4,0,17],[1,10]]),
([w54,w39,w3,w4,w0,w2],[[3,508,5],[2,12,9],[4,759,12],[1,12,16],[12,40,0],[2,25,3],[4,3,13],[1,3,11],[3,8,0],[9,2],[11,2,1],[2,0,8],[16,4,1],[4,0,13],[1,10]]),
([w15,w1,w3,w4,w0,w94],[[12],[2,9],[4,503],[1,16],[0,17],[2,9],[4,13],[1,16],[0,8],[9,2],[20,2],[2,0,8],[16,4,1],[4,0,7],[1,6,0]]),
([w53,w1,w87,w4,w0,w2],[[5],[5002],[4,21,9],[1,9,16],[0,5000,9],[2,15,3],[4,7],[1,11],[0,15,8],[14,2],[14,2],[2,0,14],[22,4],[4,0,17],[1,6,0]]),
([w103,w23,w1,w3,w4,w0],[[0,8],[0,8],[8,0],[17,4,0],[0,1,6],[5],[14,9],[4,7],[1,11],[20,15,9],[4,7],[1,11],[7,4],[11,1],[22,4]]),
([w67,w76,w1,w3,w0,w2],[[5001],[12],[2,9],[1,7,16],[0,17],[3,13,4],[9,2],[11,4,1],[4,0,17],[2,9],[1,16],[0,8],[20,2],[2,0,8],[1,6,0]]),
([w62,w15,w1,w3,w4,w6],[[533],[829],[2,9],[4,7],[1,16],[15],[2,9],[4,7],[1,16],[2,9],[4,7],[1,8],[7,2,4],[8,2,1],[16,4,1]]),
([w80,w1,w3,w4,w0,w2],[[3],[2,516,14],[4,508,7],[1,504,11],[0,501,17],[2,12,9],[4,13],[1,12,16],[12,8,0],[9,2],[20,2],[2,0,8],[16,4,1],[4,0,13],[1,0]]),
([w129,w1,w3,w4,w0,w2],[[3,23,12],[14,2],[7,13,4],[11,1],[8,0],[2,12,9],[4,13],[1,12,11],[12,8,0],[9,2],[11,2,1],[2,0,8],[16,4,1],[4,0,13],[1,10]]),
([w15,w39,w3,w4,w0,w2],[[12,501],[2,12,9],[4,500,12],[1,12,11],[12,40,0],[2,505,23],[4,13],[1,39,23],[0,8],[9,2],[20,2],[2,0,8],[16,4,1],[4,0,13],[1,0]]),
([w15,w1,w3,w4,w24,w6],[[3],[2,9],[13,542,10],[6,10],[1,16],[2,9],[22,13],[6,23],[1,8],[9,2],[9,2],[8,2,1],[4],[16,1],[16,1]]),
([w46,w82,w3,w4,w0,w2],[[3,501],[2,14],[4,3,7],[1,3,11],[3,17,0],[2,5,9],[4,5,29],[5,16,1],[5,17,0],[7,2,4],[14,2],[2,0,14],[16,4,1],[4,0,17],[1,10]]),
([w1,w3,w4,w93,w6],[[2,3,9,5],[22,12,13,3],[12,6,3,5001],[1,5,8,3],[13,9,22,2],[6,9,516,2],[8,563,1],[6,13,508,22],[16,563,1],[8,615,1,6,544]]),
([w64,w1,w3,w4,w0,w2],[[3],[2,9,14],[4,7],[1,11],[0,8,17],[2,5,14],[4,5,12],[5,12],[5,17,0],[7,2,4],[11,2,1],[2,0,14],[22,4],[4,0,17],[1,0]]),
([w136,w56,w3,w4,w0,w2],[[5],[9],[4,500,5000],[1,504,795],[0,501,683],[25,2,3],[4,3,7],[1,3,11],[3,8,0],[7,2,4],[11,2,1],[2,0,8],[13,4],[4,0,13],[1,6,0]]),
([w33,w3,w4,w169,w0,w2],[[2,5,3],[28,3,7],[12],[5,3],[3,17,0],[7,2,9],[671,2,505],[14,2],[2,0,14],[4],[16,1],[7,0,17],[606,1,504],[533,0,501],[1,6,0]]),
([w114,w33,w3,w4,w0,w2],[[12],[2,9],[7],[1,16],[0,17],[2,5,3],[4,3,29],[5,3],[3,17,0],[9,2],[14,2],[2,0,14],[16,4,1],[4,0,17],[1,6,0]]),
([w127,w56,w3,w4,w0,w2],[[5],[2],[7,4],[11,1],[8,0],[3,9,37],[4,3,7],[1,3,11],[3,8,0],[7,4],[11,1],[9,0,8],[13,4],[4,0,13],[1,6,0]]),
([w12,w75,w1,w3,w0,w2],[[4],[5,12],[2,9],[1,7,16],[0,13,7],[3,12,5],[9,2],[11,10,1],[8,6,0],[2,5,9],[5,12],[5,15],[14,2],[2,0,14],[1,6,0]]),
([w69,w8,w3,w4,w0,w2],[[3,508,5],[2,5,9],[4,5,18],[5,10,1],[5,6,0],[2,9],[4,3,41],[1,3,16],[3,6,0],[9,2],[14,2],[2,0,14],[10,4,1],[4,0,6],[1,6,0]]),
([w45,w8,w3,w4,w0,w2],[[3,508,5],[2,5,9],[4,5,18],[5,760,1],[5,792,0],[2,25,3],[4,3,7],[1,3,16],[3,6,0],[7,2,4],[10,2,1],[2,0,6],[13,4],[4,0,13],[1,6,0]]),
([w8,w1,w3,w167,w0,w2],[[3],[2,5000,502],[4,7],[1,10],[0,6],[2,5,21],[4,5,7],[5,10,1],[5,6,0],[7,2,4],[10,2,1],[2,0,6],[13,4],[4,0,13],[1,6,0]]),
([w74,w8,w1,w4,w0,w2],[[2,9],[2,5,9],[7,2,4],[14,2],[2,0,14],[3],[4,7],[1,10],[0,6],[4,5,7],[5,10,1],[5,6,0],[13,4],[4,0,13],[1,6,0]]),
([w44,w1,w58,w4,w0,w2],[[12],[5000],[4,5000,9],[1,9,14],[0,14,9],[2,5,3],[4,5,7],[5,10,1],[5,6,0],[2,4],[20,2],[2,0,8],[13,4],[4,0,13],[1,6,0]]),
([w8,w1,w153,w4,w0,w2],[[3],[2,9],[5000,7,500],[1,10],[0,6],[2,5,9],[5000,5,7],[5,10,1],[5,6,0],[7,2,4],[14,2],[2,0,14],[13,1,7],[7,0,13],[1,6,0]]),
([w117,w8,w1,w3,w0,w2],[[4,7],[5,7,4],[2,4,7],[1,4,13],[4,13],[3],[2,9],[1,10],[0,6],[2,5,9],[5,10,1],[5,6,0],[14,2],[2,0,14],[1,6,0]]),
([w68,w75,w1,w3,w0,w2],[[],[12],[2,9],[1,7,16],[0,13,7],[3,18,5],[9,2],[11,4,1],[4,0,6],[2,5,9],[5,10,1],[5,6,0],[14,2],[2,0,14],[1,6,0]]),
([w71,w36,w1,w4,w0,w2],[[9],[3,5],[4,7,18],[1,10,16],[0,6,17],[2,3,5],[18,2,7],[16,2,11],[2,6,8],[12,3],[5,3],[3,15],[16,7,13],[7,13],[16,6,17]]),
([w12,w1,w151,w3,w0,w2],[[3,12],[4],[7,9,21],[1,7,16],[0,13,7],[3,5],[3,5],[5,3],[3,15],[9,18,2],[11,10,1],[8,6,0],[14,1,9],[9,0,14],[1,6,0]])]
noncomputable def s7_D4 : List StD := [
([w142,w1,w3,w0,w2],[[3,12],[2,4,7],[1,4,16],[4,13],[2,12,3],[1,3,15],[3,15],[11,2,1],[2,0,8],[1,6,0]]),
([w17,w33,w4,w0,w2],[[2,5,3],[7,2,4],[14,2],[2,0,14],[4,3,12],[1,3,15],[3,15],[16,4,1],[4,0,17],[1,6,0]]),
([w8,w3,w4,w35,w31],[[2,16,3],[4,3,7],[1,3,15],[3,16],[7,2,4],[10,2,1],[2,0,9],[13,4],[4,0,13],[1,6,5]]),
([w7,w57,w4,w0,w2],[[2,5,12],[7,5,9],[5,9],[5,14],[19,2],[20,2],[2,0,8],[13,1,7],[7,0,13],[1,6,0]]),
([w27,w15,w3,w4,w2],[[3,5,12],[23,2,1],[7,1,4],[1,6,0],[2,5,9],[4,5,12],[5,15],[9,2],[2,20],[4,8,6]]),
([w7,w8,w86,w0,w2],[[5,9],[2,5,9],[5,9],[5,14],[2,7],[1,10],[0,6],[13,2],[2,0,13],[1,6,0]]),
([w1,w5,w90,w0,w2],[[2,18],[5,3,7],[1,3,15],[3,15],[7,2,18],[10,2,1],[2,0,6],[14,1,7],[7,0,8],[1,6,0]]),
([w13,w1,w5,w30,w0],[[3],[2,18],[0,7],[10,6,799],[2,18],[0,15,7],[15,10,19],[7,2,0],[10,2,18],[0,7]]),
([w1,w5,w30,w0,w42],[[3,5],[5,3],[5,3],[3,5],[7,0],[10,26,20],[2],[0,7],[7,0],[787,6]]),
([w83,w5,w9,w0,w2],[[2,5,3],[19,3],[5,3],[3,15],[27],[10,2,1],[2,0,6],[14,1,7],[7,0,14],[1,6,0]]),
([w1,w5,w170,w0,w2],[[2,5,3],[19,3],[5,3],[3,15],[18],[10,2,1],[2,0,6],[14,1,7],[7,0,8],[1,6,0]]),
([w79,w1,w5,w0,w2],[[3],[2,7],[1,7,11],[0,14,7],[2,5,18],[5,10,1],[5,6,0],[10,2,1],[2,0,6],[1,6,0]]),
([w77,w1,w5,w0,w2],[[3,5,19],[7,2,18],[11,7,1],[7,14],[2,5,18],[5,11,19],[5,8,19],[11,2,18],[2,20],[11,6,8]]),
([w18,w8,w5,w0,w2],[[5,7],[2,5,7],[5,7],[5,14],[2,43,19],[1,10],[0,6],[10,2,1],[2,0,6],[1,6,0]]),
([w126,w1,w5,w0,w2],[[5,3],[2],[1,7,11],[0,14,7],[3,5],[5,3],[3,15],[10,1],[6,0],[1,6,0]]),
([w1,w5,w152,w0,w2],[[3,5],[3,7,19],[5,3],[3,15],[7,27,2],[11,27,18],[8,30,18],[11,7,1],[7,14],[11,6,8]]),
([w1,w57,w9,w0,w2],[[2,5,3],[43,5,7],[5,10,1],[5,6,0],[2,7],[18,2],[2,0,8],[14,1,7],[7,0,14],[1,6,0]]),
([w66,w1,w5,w0,w2],[[5],[2,18],[1,7,14],[0,8,7],[2,18],[1,3,15],[3,15],[10,2,1],[2,0,6],[1,6,0]]),
([w1,w3,w89,w0,w94],[[2,9],[4,13],[1,16],[0,7],[13,2,4],[20,2],[2,0,7],[13,4],[4,0,13],[1,7,0]]),
([w131,w1,w3,w0,w2],[[5,12],[7,2,4],[13,4],[4,0,13],[2,14],[1,3,11],[3,17,0],[11,2,1],[2,0,14],[1,10]]),
([w80,w1,w3,w4,w6],[[3],[2,516,14],[4,508,7],[1,6,11],[2,12,9],[4,13],[1,12,8],[9,2],[8,2,1],[16,4,1]]),
([w15,w39,w3,w4,w6],[[12,6,3],[2,12,9],[4,542,12],[1,12,11],[2,578,6],[4,13],[1,8],[9,2],[8,2,1],[16,4,1]]),
([w64,w1,w3,w4,w6],[[3],[2,9,14],[4,7],[1,11],[2,5,14],[4,5,12],[5,12],[7,2,4],[11,2,1],[17,4,1]]),
([w1,w164,w168,w0,w2],[[2,5,3],[4,5,12],[5,10,1],[5,6,0],[2,4],[14,2],[2,0,8],[18,4],[4,0,17],[1,6,0]]),
([w130,w1,w3,w0,w2],[[3,12],[7,2,4],[11,4,1],[4,0,17],[2,5,9],[5,10,1],[5,6,0],[14,2],[2,0,14],[1,6,0]]),
([w44,w1,w86,w0,w2],[[12],[2,9],[1,9,14],[0,14,9],[2,5,3],[5,10,1],[5,6,0],[13,2],[2,0,8],[1,6,0]])]
noncomputable def s7_D3 : List StD := [
([w1,w163,w0,w2],[[2,5,3],[5,10,1],[5,6,0],[14,2],[2,0,8],[1,6,0]])]
def s7_D2 : List StD := []
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C3x0 : levelOK true s7_T s7_t 2 (s7_D2.map Prod.fst) ((s7_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep s7_B s7_W s7_I2 (chunks 32 s7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 32 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x0 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x1 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x2 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (2*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x3 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (3*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x4 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (4*32)).take 32) = true := by decide +kernel
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep s7_B s7_W s7_I4 (chunks 32 s7_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C5x0
  · exact s7_C5x1
  · exact s7_C5x2
  · exact s7_C5x3
  · exact s7_C5x4
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x0 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x1 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x2 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (2*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x3 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (3*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x4 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (4*32)).take 32) = true := by decide +kernel
theorem s7_I6 : LevelN true s7_T 6 s7_D6 := levelStep s7_B s7_W s7_I5 (chunks 32 s7_D6 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C6x0
  · exact s7_C6x1
  · exact s7_C6x2
  · exact s7_C6x3
  · exact s7_C6x4
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C7x0 : levelOK true s7_T s7_t 6 (s7_D6.map Prod.fst) ((s7_D7.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C7x1 : levelOK true s7_T s7_t 6 (s7_D6.map Prod.fst) ((s7_D7.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C7x2 : levelOK true s7_T s7_t 6 (s7_D6.map Prod.fst) ((s7_D7.drop (2*32)).take 32) = true := by decide +kernel
theorem s7_I7 : LevelN true s7_T 7 s7_D7 := levelStep s7_B s7_W s7_I6 (chunks 32 s7_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C7x0
  · exact s7_C7x1
  · exact s7_C7x2
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C8x0 : levelOK true s7_T s7_t 7 (s7_D7.map Prod.fst) ((s7_D8.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I8 : LevelN true s7_T 8 s7_D8 := levelStep s7_B s7_W s7_I7 (chunks 32 s7_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C8x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C9x0 : levelOK true s7_T s7_t 8 (s7_D8.map Prod.fst) ((s7_D9.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I9 : LevelN true s7_T 9 s7_D9 := levelStep s7_B s7_W s7_I8 (chunks 32 s7_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C9x0
  ))
theorem s7_L : LowN true s7_R s7_T 10 := lowSearch s7_B s7_I9 (by decide +kernel)
def stopT : Nat := 0xeae8e800e880a800eae8e800e880a800
def stopR : List Nat := [0,1,2,3,4,5]
def stopE : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,7,23),(5,14,46)]
theorem stopB : baseOK stopT stopR stopE = true := by decide +kernel
theorem stopS0 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff0000,10,[0,1,2,3,5]) := mkSlice (w:=16) stopB s7_B s7_L (by decide +kernel)
def stopZ : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,10,[0,1,2,3,5])]
theorem stopY : ∀ s ∈ stopZ, SliceN true stopR stopT s := by
  unfold stopZ
  simp only [List.forall_mem_cons]
  exact ⟨stopS0,by simp⟩
def stopC : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stopt : Tabs := (stopC.map (mkCut true stopZ),[],[],[])
theorem stopW : TabsP true stopR stopT stopt := ⟨cutsGood stopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def stopD10 : List StD := [
([w1,w3,w4,w0,w2,w185],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def stopD9 : List StD := []
theorem stopI9 : LevelN true stopT 9 stopD9 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC10x0 : levelOK true stopT stopt 9 (stopD9.map Prod.fst) ((stopD10.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI10 : LevelN true stopT 10 stopD10 := levelStep stopB stopW stopI9 (chunks 32 stopD10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC10x0
  ))
theorem stopL : LowN true stopR stopT 11 := lowSearch stopB stopI10 (by decide +kernel)
def target (x : Fin 6 → Bool) : Bool := (16927034290070398976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stopT) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

open PEqualNP.MetaComplexity

def tableFunction (x : Fin 6 → Bool) : Bool := Nat.testBit (3941132288 * 2 ^ 32 + 3900745728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def tableWitness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem tableAgreement : ∀ x : Fin 6 → Bool, tableFunction x = target x := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, tableWitness.eval (List.ofFn x) = tableFunction x := by
  decide +kernel

theorem table2 (s : ℕ) (h : HasCircuitSize 6 tableFunction s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = tableFunction x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hn := mono g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      simp [isNot, h3] at hn
  · by_cases hle : 12 ≤ s
    · exact ⟨tableWitness, by simp [Monotone2, tableWitness], by simp [Circuit.size, tableWitness]; omega, witnessEval⟩
    · exfalso
      push Not at mono
      obtain ⟨g, hg, hop⟩ := mono
      have hs' : C.gates.length ≤ s := hs
      have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
        rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
        · exact h
        · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
          simp [hop] at eq
      have correct' : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := fun x => (correct x).trans (tableAgreement x)
      obtain ⟨k', hk, run⟩ := physical true C legal (by simp) correct'
      exact excludes (u:=true) (L:=11) stopL k' (by omega) run

end PEqualNP.Outside.L_meta_93268

theorem PEqualNP.Outside.L_meta_93268 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132288 * 2 ^ 32 + 3900745728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132288 * 2 ^ 32 + 3900745728) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93268.table2
