import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1988 original clauses, 303
learned clauses, 9904 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [N K O R], [N I L S,N D F G], [P I L S]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3T A B D F, .m1F A B D G, .m2T A B E F, .m1F A B E G,
  .m1T A B E G, .m3F A B E I, .m3F A B G L, .m3T A D E F, .m1T A D E G, .m2T A D E G, .m3F A D E G, .m3F A D E L,
  .m2F A D F G, .m1F A D G I, .m3F A D G I, .m3F A E G I, .m3F A E I K, .m3F A E I L, .m3F A E J K, .m3T A F G M,
  .m3F A G I L, .m2F A I J K, .m3T A J K M, .m3T A J K O, .m1F B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G
]
private def sp1 : List (OrigSpec) := [
  .m2F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I, .m1F B D E J, .m1F B D E K, .m2F B D E K, .m3F B D E K,
  .m1F B D E L, .m2F B D E L, .m3F B D E L, .m2F B D F G, .m3F B D F G, .m1F B D F I, .m3T B D F J, .m3F B D G I,
  .m2T B D G J, .m3T B D G J, .m3F B D G K, .m2F B D G L, .m1T B D I J, .m1F B D I K, .m3T B D J M, .m3F B D K L,
  .m1T B D K M, .m2F B E F G, .m1F B E F K, .m3F B E F K, .m1F B E F L, .m3F B E F L, .m2T B E G I, .m1F B E G L
]
private def sp2 : List (OrigSpec) := [
  .m2F B E G L, .m3F B E G L, .m3F B E I K, .m3F B E I L, .m1F B E K L, .m3F B E K L, .m2T B E K M, .m1F B F G I,
  .m3T B F G J, .m1F B F G L, .m1F B F I K, .m2T B G I J, .m3F B G I K, .m3F B G I L, .m3F B G L M, .m2F B J K L,
  .m3T B J K M, .m3T B J L O, .m3F B L M O, .m3F B L M Q, .m1F D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I,
  .m1T D E F I, .m2T D E F I, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F K, .m2T D E F M, .m3T D E F M
]
private def sp3 : List (OrigSpec) := [
  .m2T D E F O, .m1F D E G I, .m1T D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m2T D E G J,
  .m1F D E G K, .m1T D E G K, .m3F D E G K, .m1F D E G L, .m3F D E G L, .m3T D E G L, .m1T D E G M, .m2T D E G O,
  .m3T D E G O, .m1T D E I J, .m2T D E I J, .m1F D E I K, .m1T D E I K, .m2F D E I K, .m2T D E I K, .m3F D E I K,
  .m3T D E I K, .m3F D E I L, .m1F D E J K, .m3F D E J K, .m3T D E J O, .m1F D E K L, .m3F D E K L, .m1T D E K M
]
private def sp4 : List (OrigSpec) := [
  .m3T D E K M, .m1T D E K O, .m2T D E K O, .m3T D E K O, .m2T D E L O, .m3F D E L O, .m1F D F G I, .m2F D F G I,
  .m3F D F G I, .m3T D F G I, .m1F D F G J, .m2F D F G J, .m3F D F G J, .m3T D F G J, .m2F D F G K, .m3T D F I J,
  .m2T D F I K, .m3T D F I M, .m3T D F I O, .m1T D F J L, .m2T D F J M, .m3T D F J M, .m1F D F J O, .m3T D F J O,
  .m1T D F K M, .m3T D F K M, .m1F D G I J, .m2T D G I J, .m3T D G I J, .m2F D G I K, .m3F D G I K, .m1F D G J K
]
private def sp5 : List (OrigSpec) := [
  .m2F D G J K, .m2F D I J K, .m3F D I J K, .m1T D I J L, .m3F D I K L, .m2T D I K O, .m3T D I K O, .m2F D J K L,
  .m1T D J K O, .m3T D J K O, .m3T D J L M, .m1T D J L O, .m3T D J M O, .m2T D K L O, .m2T D K L Q, .m3F D K M O,
  .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I, .m1F E F G K, .m2F E F G L, .m1F E F G M, .m1T E F G O,
  .m3T E F G O, .m3T E F I J, .m1F E F I K, .m2T E F I K, .m2F E F I L, .m2F E F J K, .m1F E F K L, .m2F E F K L
]
private def sp6 : List (OrigSpec) := [
  .m3F E F K L, .m1T E F K M, .m3T E F K M, .m2T E F K O, .m3T E F K O, .m3T E F L O, .m3F E F M O, .m2T E G I J,
  .m3T E G I J, .m1F E G I K, .m2F E G I K, .m2T E G I K, .m3F E G I K, .m3T E G I K, .m1F E G I L, .m2F E G I L,
  .m3F E G I L, .m1F E G I M, .m3F E G I M, .m1F E G I O, .m2T E G I O, .m1F E G J K, .m1F E G K L, .m2F E G K L,
  .m3F E G K L, .m2F E G K M, .m2T E G K O, .m2F E I J K, .m3F E I J K, .m2F E I J L, .m3T E I J L, .m3F E I J O
]
private def sp7 : List (OrigSpec) := [
  .m3T E I J O, .m2F E I K L, .m3F E I K L, .m2F E I K M, .m3F E I K M, .m1F E I K O, .m2T E I K O, .m3T E I K O,
  .m2F E I K Q, .m3F E I K Q, .m3F E I K T, .m2F E I L M, .m2T E I L M, .m3T E I L O, .m2T E I L Q, .m3T E I L Q,
  .m2F E I L T, .m1F E I M O, .m2F E I O R, .m3F E I O R, .m2F E J K L, .m3F E J K L, .m2F E J K M, .m1T E J K O,
  .m3T E J K O, .m3T E J L M, .m3T E J M O, .m2T E K L M, .m1F E K L O, .m2T E K L O, .m2T E K L S, .m3F E K M O
]
private def sp8 : List (OrigSpec) := [
  .m3F E K M Q, .m3T E K M Q, .m3F E K O Q, .m2F E K O R, .m3F E K O R, .m2F E K Q R, .m3F E K Q R, .m3F E L M O,
  .m1F E L M Q, .m3F E L M S, .m2F E L M T, .m3F E L O Q, .m3F E L Q S, .m3F E L S T, .m3T E M Q T, .m1T F G I J,
  .m2T F G I J, .m3T F G I J, .m2F F G I K, .m3T F G I K, .m3F F G I L, .m1F F G I O, .m1T F G I O, .m3F F G I R,
  .m2F F G J K, .m1T F G J M, .m2T F G J M, .m3T F G J M, .m1F F G J O, .m1T F G J O, .m3F F G K L, .m1T F G K M
]
private def sp9 : List (OrigSpec) := [
  .m3T F G K M, .m1T F G K O, .m2F F G K O, .m2T F G K O, .m3T F G K O, .m3T F G K R, .m3F F G L Q, .m1T F G M O,
  .m3T F G M R, .m1T F G O R, .m2T F G O R, .m1T F I J K, .m2F F I J K, .m2F F I J L, .m1T F I J M, .m3T F I J M,
  .m1T F I J O, .m2T F I J O, .m3T F I J O, .m2F F I K L, .m3F F I K L, .m1T F I K M, .m3T F I K M, .m2T F I K O,
  .m3T F I K O, .m2T F I L O, .m3T F I L O, .m2T F I M O, .m2F F J K L, .m3F F J K L, .m1T F J K M, .m2T F J K M
]
private def sp10 : List (OrigSpec) := [
  .m3T F J K M, .m1T F J K O, .m3T F J K O, .m3T F J K R, .m1T F J L O, .m3T F J L O, .m1T F J M O, .m2T F J M R,
  .m3T F J M R, .m2F F J O Q, .m2T F J O R, .m3T F J O R, .m3T F J Q R, .m2T F K L O, .m2T F K M O, .m3F F K M O,
  .m2F F L M S, .m3F F L M S, .m1T F M O R, .m3T F M O R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m2T G I J M,
  .m3T G I J M, .m2T G I J O, .m3T G I J O, .m2F G I K L, .m3F G I K L, .m2F G I K M, .m2T G I K M, .m3F G I K M
]
private def sp11 : List (OrigSpec) := [
  .m1T G I K O, .m2T G I K O, .m3T G I K O, .m2F G I K Q, .m3F G I K Q, .m3T G I L M, .m2T G I L O, .m3T G I L O,
  .m2F G I L Q, .m3F G I L Q, .m3T G I L Q, .m2F G I L T, .m3F G I L T, .m2T G I M O, .m2T G I O Q, .m2T G I O R,
  .m2F G I Q T, .m2F G I S T, .m2F G J K L, .m3F G J K L, .m1F G J K M, .m1T G J K M, .m3T G J K M, .m2T G J K O,
  .m3T G J K O, .m1T G J L M, .m3T G J L M, .m1T G J L O, .m2F G J M Q, .m2F G J O Q, .m3F G J O Q, .m3T G K L M
]
private def sp12 : List (OrigSpec) := [
  .m2T G K L O, .m2F G K L Q, .m2F G K L T, .m1F G K M O, .m3F G K M O, .m3T G K M Q, .m2F G K O R, .m3F G K O R,
  .m2F G K S T, .m3F G L M O, .m2F G L M S, .m3F G L M S, .m2F G L Q S, .m3F G L Q S, .m2F I J K L, .m3F I J K L,
  .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K S, .m2F I J L S, .m2T I J M O, .m3F I J M O, .m2F I J M Q,
  .m2F I J O Q, .m3F I J O Q, .m3T I K L M, .m1T I K L Q, .m2F I K L Q, .m2T I K L T, .m1F I K M O, .m3F I K M O
]
private def sp13 : List (OrigSpec) := [
  .m3F I K M Q, .m2F I K M S, .m3F I K M S, .m3F I K Q R, .m2T I L M O, .m3F I L M O, .m3F I L M S, .m3F I L Q R,
  .m3F I L Q S, .m1T I L Q T, .m1F I L R S, .m3F I L R S, .m1T I L S T, .m3T I L S T, .m2T I M O R, .m3F I M Q R,
  .m3F I M Q S, .m2T I O Q R, .m2F I O Q S, .m1F J K L O, .m1F J K L Q, .m3F J K L Q, .m3F J K L T, .m1F J K M O,
  .m2T J K M O, .m3F J K M O, .m2F J K M Q, .m2T J K M Q, .m3T J K M Q, .m3F J K M R, .m1T J K O Q, .m1T J K O R
]
private def sp14 : List (OrigSpec) := [
  .m3F J K Q R, .m1T J M O Q, .m2F J M O Q, .m2T J M O Q, .m3F J M O Q, .m3T J M O Q, .m1T J M O R, .m2F J M O R,
  .m3T J M O R, .m3T J M Q R, .m1F J M R S, .m3F J O Q R, .m2T K L M Q, .m3T K L M Q, .m2T K L O R, .m2T K L Q R,
  .m2T K L Q S, .m1T K L Q T, .m3F K L Q T, .m1F K L R S, .m1T K L S T, .m1F K M O R, .m2T K M O R, .m3T K M O R,
  .m2T K M Q R, .m3T K M Q R, .m2F K M Q S, .m1F K M R S, .m3F K M R S, .m2F K O Q R, .m2F K O Q S, .m2F K O R S
]
private def sp15 : List (OrigSpec) := [
  .m3F K O R S, .m2F K Q R S, .m3F K Q R S, .m3T K Q S T, .m1F L M O Q, .m3F L M O Q, .m1F L M S T, .m2F L M S T,
  .m3F L M S T, .m2T L O Q R, .m2F L O R S, .m2F L Q R S, .m3F L Q R T, .m2F L Q S T, .m2T L Q S T, .m3F L Q S T,
  .m2T M O Q R, .m3F M O Q R, .m3T M O Q R, .m1T M O Q S, .m2F M O R S, .m3F M O R S, .m2F M O S T, .m1T M Q R S,
  .m2F M Q R S, .m2F M Q S T, .m3F M Q S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F K, .k5 A B D F L, .k5 A B D F M, .k5 A B D F O, .k5 A B D G J, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J,
  .k5 A B D J M, .k5 A B D L O, .k5 A B E F J, .k5 A B E F M, .k5 A B E G J, .k5 A B E G M, .k5 A B E G O, .k5 A B E I J,
  .k5 A B E K O, .k5 A B F G J, .k5 A B F G M, .k5 A B F G O, .k5 A B F I J, .k5 A B F K O, .k5 A B G I J, .k5 A D E F J,
  .k5 A D E F M, .k5 A D E G J, .k5 A D E G O, .k5 A D E G R, .k5 A D E I J, .k5 A D E J M, .k5 A D E J O, .k5 A D E K O
]
private def sp17 : List (OrigSpec) := [
  .k5 A D E L M, .k5 A D F I J, .k5 A D F J M, .k5 A D F J O, .k5 A D G I J, .k5 A D G J M, .k5 A D G J O, .k5 A D G K M,
  .k5 A D G K O, .k5 A D G M R, .k5 A D G O R, .k5 A D I J M, .k5 A E F G M, .k5 A E F G O, .k5 A E F J O, .k5 A E F M R,
  .k5 A E G I J, .k5 A E G J M, .k5 A E G K M, .k5 A E J L O, .k5 A E J M R, .k5 A E J O R, .k5 A F G I J, .k5 A F G J M,
  .k5 A F G J O, .k5 A F G K O, .k5 A F G O R, .k5 A F I J O, .k5 A F I K O, .k5 A F J K O, .k5 A F J O R, .k5 A F M O R
]
private def sp18 : List (OrigSpec) := [
  .k5 A G I J M, .k5 A I K M O, .k5 A J K M O, .k5 A J M Q R, .k5 A J O Q R, .k5 B D F I J, .k5 B D F J M, .k5 B D F J O,
  .k5 B D F K M, .k5 B D F K O, .k5 B D F L O, .k5 B D F M R, .k5 B D F O R, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O,
  .k5 B D G K O, .k5 B D G M R, .k5 B D G O R, .k5 B D I J M, .k5 B D I K M, .k5 B D I K O, .k5 B D J K O, .k5 B D J M R,
  .k5 B D J O R, .k5 B D M O R, .k5 B E F G J, .k5 B E F G M, .k5 B E F G O, .k5 B E F I J, .k5 B E F J M, .k5 B E F J O
]
private def sp19 : List (OrigSpec) := [
  .k5 B E F K O, .k5 B E F M R, .k5 B E F O R, .k5 B E G I J, .k5 B E G K O, .k5 B E G M R, .k5 B E I J O, .k5 B E I K O,
  .k5 B E I K Q, .k5 B E I L M, .k5 B E I M O, .k5 B E I M R, .k5 B E J L O, .k5 B E J O R, .k5 B E K O Q, .k5 B E L M O,
  .k5 B F G J M, .k5 B F G K M, .k5 B F G K O, .k5 B F G M O, .k5 B F I K O, .k5 B F J K O, .k5 B F J O R, .k5 B F L M O,
  .k5 B G I J O, .k5 B G I L O, .k5 B G J K O, .k5 B G J O R, .k5 B I K M O, .k5 B J M O R, .k5 B J O Q R, .k5 D E F I J
]
private def sp20 : List (OrigSpec) := [
  .k5 D E F J M, .k5 D E F J O, .k5 D E F J R, .k5 D E F K M, .k5 D E F K O, .k5 D E F L O, .k5 D E F M R, .k5 D E F O R,
  .k5 D E G I J, .k5 D E G J M, .k5 D E G J O, .k5 D E G J R, .k5 D E G K M, .k5 D E G K O, .k5 D E G L O, .k5 D E G M R,
  .k5 D E G O R, .k5 D E I J M, .k5 D E I J O, .k5 D E I K M, .k5 D E I K O, .k5 D E I L M, .k5 D E I L O, .k5 D E I L Q,
  .k5 D E I M O, .k5 D E I O R, .k5 D E I Q R, .k5 D E J K M, .k5 D E J K O, .k5 D E J L M, .k5 D E J L O, .k5 D E J M O
]
private def sp21 : List (OrigSpec) := [
  .k5 D E J M R, .k5 D E J O R, .k5 D E K L M, .k5 D E K M O, .k5 D E K O Q, .k5 D E L M O, .k5 D E M O R, .k5 D E O Q R,
  .k5 D F G K O, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O, .k5 D F I L O, .k5 D F I M O, .k5 D F I O R, .k5 D F I Q R,
  .k5 D F J K M, .k5 D F J K O, .k5 D F J L M, .k5 D F J L O, .k5 D F J M R, .k5 D F J M T, .k5 D F J O Q, .k5 D F J O R,
  .k5 D F J Q R, .k5 D F K M O, .k5 D F K Q R, .k5 D F M O R, .k5 D F O Q R, .k5 D G I J M, .k5 D G I J O, .k5 D G I K O
]
private def sp22 : List (OrigSpec) := [
  .k5 D G I L M, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M Q, .k5 D G I O R, .k5 D G I Q R, .k5 D G J K O, .k5 D G J L M,
  .k5 D G J O R, .k5 D G J Q R, .k5 D G K M O, .k5 D G K Q R, .k5 D G L M O, .k5 D G L M Q, .k5 D G O Q R, .k5 D I K L M,
  .k5 D I K M O, .k5 D I K Q R, .k5 D I O Q R, .k5 D J K M O, .k5 D J K Q R, .k5 D J M O R, .k5 D J M Q R, .k5 D J O Q R,
  .k5 D L Q R T, .k5 E F G I J, .k5 E F G K M, .k5 E F G K O, .k5 E F G L O, .k5 E F G M O, .k5 E F G O R, .k5 E F I K M
]
private def sp23 : List (OrigSpec) := [
  .k5 E F I K O, .k5 E F I L O, .k5 E F J K M, .k5 E F J K O, .k5 E F J L M, .k5 E F J O R, .k5 E F K L M, .k5 E F K M O,
  .k5 E F K O Q, .k5 E F L M O, .k5 E F M O R, .k5 E G I J M, .k5 E G I J O, .k5 E G I J Q, .k5 E G I K M, .k5 E G I K O,
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G J K M, .k5 E G J K O, .k5 E G J O R, .k5 E G K M O, .k5 E G K O Q,
  .k5 E G L M O, .k5 E G L M Q, .k5 E G L O R, .k5 E I K M O, .k5 E I K O Q, .k5 E I K Q R, .k5 E I L M O, .k5 E I L Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 E I O Q R, .k5 E J K M O, .k5 E J K O Q, .k5 E J M O R, .k5 E J O Q R, .k5 E K L M O, .k5 E K L O Q, .k5 E K L O R,
  .k5 E K L Q R, .k5 E K M Q R, .k5 E K Q S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M,
  .k5 F G I K O, .k5 F G I L O, .k5 F G I L Q, .k5 F G I M O, .k5 F G I M R, .k5 F G I O Q, .k5 F G I O R, .k5 F G I Q R,
  .k5 F G J K M, .k5 F G J K O, .k5 F G J M O, .k5 F G J M R, .k5 F G J O R, .k5 F G J Q R, .k5 F G K L M, .k5 F G K M O
]
private def sp25 : List (OrigSpec) := [
  .k5 F G K O Q, .k5 F G K Q R, .k5 F G L M O, .k5 F G L M Q, .k5 F G M O R, .k5 F G M Q R, .k5 F G O Q R, .k5 F G O R T,
  .k5 F G R S T, .k5 F I J M R, .k5 F I J O R, .k5 F I K L M, .k5 F I K M O, .k5 F I K O Q, .k5 F I K Q R, .k5 F I L M O,
  .k5 F I L O R, .k5 F I L Q R, .k5 F I L S T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I O R T, .k5 F I O S T,
  .k5 F J K M O, .k5 F J K M R, .k5 F J K O Q, .k5 F J K O S, .k5 F J K Q R, .k5 F J K S T, .k5 F J M O Q, .k5 F J M O R
]
private def sp26 : List (OrigSpec) := [
  .k5 F J M Q R, .k5 F J M R T, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O R T, .k5 F J Q R T, .k5 F J R S T, .k5 F K M O R,
  .k5 F K M S T, .k5 F K O Q R, .k5 F M O Q R, .k5 F M O R T, .k5 F M R S T, .k5 F O Q R T, .k5 F O Q S T, .k5 G I J M O,
  .k5 G I J M R, .k5 G I J O R, .k5 G I K L M, .k5 G I K M O, .k5 G I K O Q, .k5 G I K Q R, .k5 G I L M O, .k5 G I L Q R,
  .k5 G I L Q S, .k5 G I L S T, .k5 G I M O R, .k5 G I M Q R, .k5 G I M S T, .k5 G I O Q R, .k5 G I O R T, .k5 G I Q R T
]
private def sp27 : List (OrigSpec) := [
  .k5 G J K M O, .k5 G J K O Q, .k5 G J K Q R, .k5 G J L Q R, .k5 G J M O R, .k5 G J M Q R, .k5 G J O Q R, .k5 G K L M Q,
  .k5 G K M O Q, .k5 G K Q S T, .k5 G M O Q R, .k5 G O Q S T, .k5 I J O Q R, .k5 I K L M Q, .k5 I K M O Q, .k5 I K M O T,
  .k5 I K M Q R, .k5 I K M S T, .k5 I L M Q R, .k5 I L M Q T, .k5 I L O Q R, .k5 I L Q S T, .k5 I M O Q R, .k5 I M Q S T,
  .k5 I O Q S T, .k5 J K M O R, .k5 J K M Q R, .k5 J K M S T, .k5 J K O Q R, .k5 J K Q R T, .k5 J K Q S T, .k5 J M O Q R
]
private def sp28 : List (OrigSpec) := [
  .k5 J M O R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O Q R T, .k5 J O Q S T, .k5 K L M O R, .k5 K L M Q R, .k5 K L M Q T,
  .k5 K L Q R T, .k5 K M Q S T, .k5 M O Q R T, .k5 M O Q S T, .k6 A B D E F G, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G Q,
  .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I Q, .k6 A B D E I T, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L O,
  .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E O Q, .k6 A B D F G J, .k6 A B D G I L, .k6 A B D G I Q, .k6 A B D G K L
]
private def sp29 : List (OrigSpec) := [
  .k6 A B D I K L, .k6 A B D J K L, .k6 A B D J K M, .k6 A B D L M S, .k6 A B D L Q S, .k6 A B D L S T, .k6 A B E F G Q, .k6 A B E F G S,
  .k6 A B E F G T, .k6 A B E F M S, .k6 A B E G I L, .k6 A B E G K L, .k6 A B E G L T, .k6 A B E I K L, .k6 A B E L M S, .k6 A B E L Q S,
  .k6 A B E L S T, .k6 A B E M O Q, .k6 A B E O R S, .k6 A B E Q S T, .k6 A B F G M S, .k6 A B F I L T, .k6 A B G I K L, .k6 A B G J K L,
  .k6 A B G K L Q, .k6 A B G K L T, .k6 A B G L M Q, .k6 A B G L M S, .k6 A B G L Q S, .k6 A B G L R S, .k6 A B G L S T, .k6 A B G Q S T
]
private def sp30 : List (OrigSpec) := [
  .k6 A B I J K L, .k6 A B I K L T, .k6 A B L M Q R, .k6 A B L M Q S, .k6 A B L M S T, .k6 A B L O R S, .k6 A B L Q R S, .k6 A B L Q S T,
  .k6 A D E F G L, .k6 A D E F G S, .k6 A D E F G T, .k6 A D E F K L, .k6 A D E F M S, .k6 A D E G I L, .k6 A D E G I T, .k6 A D E G J L,
  .k6 A D E G K L, .k6 A D E G L S, .k6 A D E G L T, .k6 A D E G Q S, .k6 A D E I K L, .k6 A D E I K M, .k6 A D E I L T, .k6 A D E I M S,
  .k6 A D E I Q S, .k6 A D E L M Q, .k6 A D E L M S, .k6 A D E L Q S, .k6 A D E L S T, .k6 A D F G K L, .k6 A D F J K L, .k6 A D G I K L
]
private def sp31 : List (OrigSpec) := [
  .k6 A D G I L T, .k6 A D G J K L, .k6 A D G L Q S, .k6 A D G L S T, .k6 A D I J K L, .k6 A D L M S T, .k6 A D L Q R S, .k6 A E F K L Q,
  .k6 A E G I K L, .k6 A E G K L Q, .k6 A E G L M S, .k6 A E G Q S T, .k6 A E I J K L, .k6 A E I K L Q, .k6 A E J K L Q, .k6 A E J K L T,
  .k6 A E K O R S, .k6 A E K Q R S, .k6 A E L M Q S, .k6 A E L M S T, .k6 A E L O R S, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A F G I K L,
  .k6 A F G J K L, .k6 A F I L Q T, .k6 A G I K L T, .k6 A G L M Q S, .k6 A G L M S T, .k6 A G L O R S, .k6 A G L Q S T, .k6 A I J K L Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A I J K L T, .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q S T, .k6 A L Q R S T, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G M,
  .k6 B D E F G Q, .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I K, .k6 B D E F I L, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F O Q,
  .k6 B D E G I K, .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G I Q, .k6 B D E G I T, .k6 B D E G K L, .k6 B D E G L Q, .k6 B D E G L S,
  .k6 B D E G L T, .k6 B D E G O Q, .k6 B D E G Q T, .k6 B D E G S T, .k6 B D E I J K, .k6 B D E I K L, .k6 B D E I K M, .k6 B D E I L T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D E I M S, .k6 B D E I O Q, .k6 B D E I Q T, .k6 B D E J K L, .k6 B D E K L T, .k6 B D E K M Q, .k6 B D E K M S, .k6 B D E K O R,
  .k6 B D E K R S, .k6 B D E K S T, .k6 B D E L M S, .k6 B D E L O Q, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L S T, .k6 B D E O R S,
  .k6 B D E Q R S, .k6 B D F G I K, .k6 B D F G I L, .k6 B D F G I O, .k6 B D F G I Q, .k6 B D F G J K, .k6 B D F G J M, .k6 B D F G J O,
  .k6 B D F G K L, .k6 B D F G L O, .k6 B D F G L Q, .k6 B D F G L S, .k6 B D F G L T, .k6 B D F G M O, .k6 B D F G O Q, .k6 B D F G Q S
]
private def sp34 : List (OrigSpec) := [
  .k6 B D F I K L, .k6 B D F I L Q, .k6 B D F I L T, .k6 B D F I O Q, .k6 B D F J K L, .k6 B D F J O Q, .k6 B D G I K L, .k6 B D G J K L,
  .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I K L T, .k6 B D I K M S, .k6 B D I K Q S, .k6 B D J K L T, .k6 B D K M Q S,
  .k6 B D K M R S, .k6 B D K O R S, .k6 B D K Q R S, .k6 B D L M Q S, .k6 B D L M S T, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T,
  .k6 B E F I K L, .k6 B E G I K L, .k6 B E G J K L, .k6 B E I J K L, .k6 B E I K L T, .k6 B E K O R S, .k6 B E L M Q S, .k6 B E L M S T
]
private def sp35 : List (OrigSpec) := [
  .k6 B E L O R S, .k6 B E L Q R S, .k6 B E L Q S T, .k6 B F G I K L, .k6 B F G I L T, .k6 B F G J K L, .k6 B F I K M Q, .k6 B F I O R S,
  .k6 B F K O R S, .k6 B F L O R S, .k6 B G I K L Q, .k6 B G I K L T, .k6 B G I K M Q, .k6 B G I K M R, .k6 B G I K M S, .k6 B G I K Q S,
  .k6 B G I M O Q, .k6 B G K O R S, .k6 B G K Q R S, .k6 B G L M Q R, .k6 B G L M Q S, .k6 B G L M S T, .k6 B G L O R S, .k6 B G L Q R S,
  .k6 B G L Q S T, .k6 B G M Q R S, .k6 B I J K L Q, .k6 B I J K L R, .k6 B I J K L T, .k6 B I J M O Q, .k6 B L M O R S, .k6 B L M Q R S
]
private def sp36 : List (OrigSpec) := [
  .k6 B L M Q S T, .k6 D E G I K M, .k6 D E L Q R S, .k6 D F G I K L, .k6 D F G I L Q, .k6 D F G I L T, .k6 D F G J K L, .k6 D F G K L Q,
  .k6 D F G K L T, .k6 D F I J K L, .k6 D F I K L T, .k6 D F J K L Q, .k6 D F J K L S, .k6 D F J K L T, .k6 D F K O R S, .k6 D G J K L T,
  .k6 D G K M Q S, .k6 D I J K L Q, .k6 D I J K L T, .k6 E F G J K L, .k6 E F G J M Q, .k6 E F I J K L, .k6 E F I K L Q, .k6 E F I K L T,
  .k6 E F I K M O, .k6 E F I K M S, .k6 E F J K L T, .k6 E F J O R S, .k6 E F K L Q T, .k6 E F K M O Q, .k6 E F K O R S, .k6 E G I K L Q
]
private def sp37 : List (OrigSpec) := [
  .k6 E G I K L T, .k6 E G I K M O, .k6 E G I K M Q, .k6 E G I K M S, .k6 E G I K O R, .k6 E G I K Q S, .k6 E G I M O Q, .k6 E G I O R S,
  .k6 E G J K L Q, .k6 E G J K L T, .k6 E G J O Q S, .k6 E G K M R S, .k6 E G K O R S, .k6 E G K Q R S, .k6 E G K Q S T, .k6 E G L M Q S,
  .k6 E G L M S T, .k6 E G L Q R S, .k6 E G L Q S T, .k6 E G M O R S, .k6 E G M Q R S, .k6 E I J K L Q, .k6 E I J K L T, .k6 E I K L Q T,
  .k6 E I K M O R, .k6 E I K M Q T, .k6 E I K M R S, .k6 E I K O R S, .k6 E I K Q R S, .k6 E I M Q S T, .k6 E K M O R S, .k6 E K O R S T
]
private def sp38 : List (OrigSpec) := [
  .k6 E L M O R S, .k6 E L M Q R S, .k6 E L M Q S T, .k6 F I J K L Q, .k6 F I J K L T, .k6 F I K O R S, .k6 F K O R S T, .k6 G I K L Q T,
  .k6 G I K M R S, .k6 G I K O R S, .k6 G I M Q S T, .k6 G J K L R S, .k6 G K M O R S, .k6 G K O R S T, .k6 G L M O R S, .k6 G L M Q R S,
  .k6 G L M Q S T, .k6 G L Q R S T, .k6 I J K L Q T, .k6 I J K R S T, .k6 I J M Q S T, .k6 I J O R S T, .k6 I K M O R S, .k6 I K O R S T,
  .k6 K M O R S T, .k6 K O Q R S T, .k6 L M O Q R S, .k6 L M O R S T, .k6 L M Q R S T, .k6 L O Q R S T, .j44 A G B E D F, .j35 A G B B D E
]
private def sp39 : List (OrigSpec) := [
  .j35 A G B D E F, .j35 A G E B D F, .j44 A I B D D G, .j44 A I B D F G, .j44 A I B E D G, .j44 A I D E F G, .j35 A I B D E G, .j35 A I E B D G,
  .j35 A I G B D E, .j35 A I G D E F, .j44 A J B G D E, .j44 A J B I D E, .j44 A J B I F G, .j44 A J D E F G, .j44 A J D I B F, .j44 A J D I B G,
  .j44 A J D I E F, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D G, .j44 A J E I F G, .j44 A J G I B D, .j44 A J G I D E, .j35 A J E B D E,
  .j35 A J E B D G, .j35 A J I B D E, .j35 A J I D E G, .j44 A K B D F G, .j44 A K B E D G, .j44 A L B D F I, .j44 A L B D J K, .j44 A L B E J K
]
private def sp40 : List (OrigSpec) := [
  .j44 A L D E J K, .j44 A L E G G I, .j35 A L B B D E, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D E K, .j35 A L B D I K, .j35 A L B F G I,
  .j35 A L B F G K, .j35 A L B F J K, .j35 A L B G I K, .j35 A L D F G I, .j35 A L E B D G, .j35 A L E B D I, .j35 A L E D I K, .j35 A L E F J K,
  .j35 A L E G I K, .j35 A L G B D E, .j35 A L G B D K, .j35 A L G B F K, .j44 A M B D F G, .j44 A M B G D E, .j44 A M E G B D, .j44 A M E G D F,
  .j44 A M G I B D, .j44 A M G I D E, .j44 A M G L F J, .j35 A M L B D E, .j35 A M L B E K, .j35 A M L B G K, .j35 A M L B I K, .j35 A M L D E G
]
private def sp41 : List (OrigSpec) := [
  .j35 A M L D E I, .j35 A M L E I K, .j35 A M L F G J, .j35 A M L G I K, .j35 A M L I J K, .j44 A O E K D G, .j44 A O E L D G, .j35 A Q L E G O,
  .j44 B G E F D E, .j35 B I D D F G, .j35 B I E D F G, .j35 B I G D E F, .j44 B J D F D E, .j44 B J D I F G, .j44 B J E I D F, .j44 B J E I F G,
  .j44 B J G I D E, .j44 B J G I D F, .j35 B J I D E G, .j35 B J I D F G, .j44 B K D F D E, .j44 B K E F D E, .j35 B K G D E F, .j35 B L E D E K,
  .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G K, .j35 B L E D I K, .j35 B L E D J K, .j35 B L E F G I, .j35 B L E F I K
]
private def sp42 : List (OrigSpec) := [
  .j35 B L E G I K, .j35 B L E I J K, .j35 B L G D E F, .j35 B L G D E I, .j35 B L G D E K, .j35 B L G D F G, .j35 B L G D F I, .j35 B L G D F K,
  .j35 B L G D I K, .j35 B L G D J K, .j35 B L G E F K, .j35 B L G F I K, .j44 B M D F I J, .j44 B M E I D F, .j44 B M F K D E, .j44 B M G I D E,
  .j44 B M G I D F, .j44 B M G K D F, .j44 B M G L D E, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E K, .j35 B M L D F G,
  .j35 B M L D F I, .j35 B M L D F K, .j35 B M L D I K, .j35 B M L E I K, .j35 B M L F G I, .j35 B M L G I K, .j35 B M L I J K, .j44 B O E I D F
]
private def sp43 : List (OrigSpec) := [
  .j44 B O E I D J, .j44 B O E K D I, .j44 B O F K D J, .j44 B O G I D J, .j44 B O G K D F, .j44 B O G K D I, .j44 B O G L D J, .j44 B O G L E F,
  .j44 B O I J D F, .j44 B O I K D F, .j44 B O I K E G, .j44 B O L M D F, .j35 B O E D F J, .j35 B O L D F G, .j35 B Q E J K L, .j35 B Q G F K M,
  .j35 B Q G J K L, .j35 B Q L D E K, .j35 B Q L D F I, .j35 B Q L D G K, .j35 B Q L D I K, .j35 B Q L D I O, .j35 B Q L D M O, .j35 B Q L E G O,
  .j35 B Q L E I M, .j35 B Q L F G I, .j35 B Q L G I K, .j35 B Q L G J O, .j35 B Q L G M O, .j44 D J E I F G, .j44 D J G I E F, .j44 D K E G F J
]
private def sp44 : List (OrigSpec) := [
  .j35 D K E F G I, .j35 D K E F I J, .j44 D L E F F J, .j44 D L E F J K, .j44 D L E G F I, .j44 D L E G J K, .j35 D L E F G I, .j35 D L E F G J,
  .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L G F I K, .j35 D L G F J K,
  .j35 D L G I J K, .j44 D M E G F I, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E K F G, .j44 D M E K F J, .j44 D M E L F G, .j44 D M E L G I,
  .j44 D M E L G K, .j44 D M E L I K, .j44 D M E L J K, .j44 D M G I F J, .j44 D M G K F J, .j44 D M G L F K, .j44 D M I J F G, .j44 D M I K F G
]
private def sp45 : List (OrigSpec) := [
  .j44 D M J K F J, .j44 D M K L F G, .j35 D M K F G I, .j35 D M L F G I, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L I J K, .j44 D O E G F M,
  .j44 D O E I F G, .j44 D O E I F J, .j44 D O E I F M, .j44 D O E I J M, .j44 D O E J F G, .j44 D O E J F M, .j44 D O E K F G, .j44 D O E K F I,
  .j44 D O E K F J, .j44 D O E K F M, .j44 D O E K G I, .j44 D O E K G J, .j44 D O E K G M, .j44 D O E K J M, .j44 D O E L F G, .j44 D O E L F M,
  .j44 D O E L J M, .j44 D O F K J M, .j44 D O F K K M, .j44 D O G I G M, .j44 D O G J F M, .j44 D O G K F J, .j44 D O G K F M, .j44 D O G K K M
]
private def sp46 : List (OrigSpec) := [
  .j44 D O G L F M, .j44 D O I J F G, .j44 D O I J F M, .j44 D O I J G M, .j44 D O I K F G, .j44 D O I K F J, .j44 D O I K F M, .j44 D O I K G M,
  .j44 D O I K J M, .j44 D O I K K M, .j44 D O J K F G, .j44 D O K L F G, .j44 D O K L F M, .j44 D O K M F J, .j35 D O E F G M, .j35 D O K F G I,
  .j35 D O K F G J, .j35 D O K G J M, .j35 D O K I J M, .j35 D O L F J M, .j35 D O L G I M, .j44 D Q E I J O, .j44 D Q E I M O, .j44 D Q E K F O,
  .j44 D Q E K G J, .j44 D Q E K G O, .j44 D Q E K J O, .j44 D Q E K M O, .j44 D Q E L G O, .j44 D Q E L J O, .j44 D Q E L L O, .j44 D Q E L M O
]
private def sp47 : List (OrigSpec) := [
  .j44 D Q E M G O, .j44 D Q G I F O, .j44 D Q G K J O, .j44 D Q G L J M, .j44 D Q G L J O, .j44 D Q G L M O, .j44 D Q I K F O, .j44 D Q I K G J,
  .j44 D Q I K G O, .j44 D Q I K J O, .j44 D Q I L G O, .j44 D Q J K F O, .j44 D Q K O F J, .j44 D Q K O G J, .j44 D Q L M G O, .j44 D Q L M J O,
  .j35 D Q E F M O, .j35 D Q L F G I, .j35 D Q L F G O, .j35 D Q L F J M, .j35 D Q L F J O, .j35 D Q L G I K, .j35 D Q L G J K, .j35 D Q L G J O,
  .j35 D Q L I J O, .j35 D Q L K M O, .j44 D R E G F M, .j44 D R I O F M, .j44 D R J K F G, .j44 D R L Q F M, .j44 D R M O F J, .j35 D S L G I Q
]
private def sp48 : List (OrigSpec) := [
  .j35 D S L G O Q, .j44 E J G I F G, .j44 E K G I F J, .j35 E K G F I J, .j44 E L F G J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G G I K,
  .j35 E L G I J K, .j35 E L I F G I, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L K F J K, .j44 E M F L I K,
  .j44 E M G K F I, .j44 E M G K F J, .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I J F G, .j44 E M I K F G, .j44 E M I K F J,
  .j44 E M I L F G, .j44 E M I L G K, .j44 E M I L J K, .j44 E M K L F G, .j35 E M G F I K, .j35 E M G G I K, .j35 E M I F G K, .j35 E M L F G I
]
private def sp49 : List (OrigSpec) := [
  .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G I L, .j35 E M L G J K, .j35 E M L I J K,
  .j44 E O F K J M, .j44 E O G K F G, .j44 E O G K F I, .j44 E O G K F J, .j44 E O G K F M, .j44 E O G K J M, .j44 E O G L F M, .j44 E O G M F J,
  .j44 E O I J F G, .j44 E O I K F G, .j44 E O I K F J, .j44 E O I K F M, .j44 E O I K G J, .j44 E O I K G M, .j44 E O I K K M, .j44 E O I L F G,
  .j44 E O I L F J, .j44 E O J K F G, .j44 E O J K F M, .j44 E O K L F G, .j44 E O K L F M, .j44 E O K M F J, .j44 E O K M G I, .j44 E O L M F I
]
private def sp50 : List (OrigSpec) := [
  .j44 E O L M F J, .j44 E O L M G I, .j35 E O K F J M, .j35 E O K G I M, .j35 E O K G J M, .j35 E O K I J M, .j35 E O L F G M, .j35 E O L G J M,
  .j35 E O L I J M, .j44 E Q F K J O, .j44 E Q F K K O, .j44 E Q F K M O, .j44 E Q F L J K, .j44 E Q F L J O, .j44 E Q F L M O, .j44 E Q F M I K,
  .j44 E Q F M I O, .j44 E Q G K F O, .j44 E Q G K I M, .j44 E Q G K J O, .j44 E Q G K M O, .j44 E Q G L F O, .j44 E Q G L I O, .j44 E Q G L J O,
  .j44 E Q G L K O, .j44 E Q G L M O, .j44 E Q G M F I, .j44 E Q G M F K, .j44 E Q G M F O, .j44 E Q G M J O, .j44 E Q I J G O, .j44 E Q I K G J
]
private def sp51 : List (OrigSpec) := [
  .j44 E Q I K G O, .j44 E Q I K J O, .j44 E Q I L G O, .j44 E Q I L J O, .j44 E Q I L K M, .j44 E Q I L K O, .j44 E Q I L M O, .j44 E Q I M F O,
  .j44 E Q I M G J, .j44 E Q I M G K, .j44 E Q I M G O, .j44 E Q I M J O, .j44 E Q K L G O, .j44 E Q K M F O, .j44 E Q K M G O, .j44 E Q K M J O,
  .j44 E Q K O G I, .j44 E Q L M F I, .j44 E Q L M G J, .j44 E Q L M G O, .j44 E Q L M I K, .j44 E Q L M K O, .j35 E Q G F I L, .j35 E Q G F K L,
  .j35 E Q G I K M, .j35 E Q G J K L, .j35 E Q G J K M, .j35 E Q I F G K, .j35 E Q I J K L, .j35 E Q K I J O, .j35 E Q K I M O, .j35 E Q L F G I
]
private def sp52 : List (OrigSpec) := [
  .j35 E Q L F G J, .j35 E Q L F G M, .j35 E Q L F G O, .j35 E Q L F I K, .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F J K, .j35 E Q L F J M,
  .j35 E Q L F J O, .j35 E Q L F M O, .j35 E Q L G I K, .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G J K, .j35 E Q L G J M, .j35 E Q L G J O,
  .j35 E Q L G K M, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I J O, .j35 E Q L I K M, .j35 E Q L I M O, .j35 E Q L K M O, .j44 E R I L F G,
  .j44 E R J K K O, .j44 E R K M J O, .j44 E R L Q G O, .j44 E R L Q I O, .j44 E R L Q K O, .j44 E R O Q L Q, .j35 E R K F K M, .j44 E S F L L M
]
private def sp53 : List (OrigSpec) := [
  .j44 E S I J K M, .j44 E S I L G R, .j44 E S I L L M, .j44 E S I L O Q, .j44 E S K L L Q, .j35 E S G I K M, .j35 E S G I K Q, .j35 E S G J O Q,
  .j35 E S G J O R, .j35 E S G K M R, .j35 E S G K O R, .j35 E S G L M Q, .j35 E S G M O Q, .j35 E S L F I K, .j35 E S L F I M, .j35 E S L F I Q,
  .j35 E S L F O R, .j35 E S L G I M, .j35 E S L G I O, .j35 E S L G I Q, .j35 E S L G J K, .j35 E S L G J M, .j35 E S L G J Q, .j35 E S L G K M,
  .j35 E S L G K Q, .j35 E S L G K R, .j35 E S L G L Q, .j35 E S L G O Q, .j35 E S L G O R, .j35 E S L I J K, .j35 E S L I K M, .j35 E S L I K Q
]
private def sp54 : List (OrigSpec) := [
  .j35 E S L I K R, .j35 E S L I M Q, .j35 E S L I M R, .j35 E S L I O Q, .j35 E S L I O R, .j35 E S L I Q R, .j35 E S L J O R, .j35 E S L K M Q,
  .j35 E S L K M R, .j35 E S L K O R, .j35 E S L K Q R, .j35 E S Q K O R, .j44 E T G K K L, .j35 E T G I K L, .j35 E T G J K L, .j35 E T G L M S,
  .j35 E T G L Q S, .j35 E T I G I L, .j35 E T L G L S, .j35 E T L I K S, .j35 E T L I M S, .j35 E T L I Q S, .j35 E T L K M S, .j35 E T L K Q S,
  .j35 E T L M Q S, .j35 F L G I J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F O G I J M, .j44 F O G K J M, .j44 F O G K K M, .j44 F O G L I M
]
private def sp55 : List (OrigSpec) := [
  .j44 F O G L J M, .j44 F O G L K M, .j44 F O I K J M, .j44 F O I K K M, .j44 F Q G I M O, .j44 F Q G K J O, .j44 F Q G K M O, .j44 F Q G L I K,
  .j44 F Q G L I O, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L M O, .j44 F Q G M I K, .j44 F Q I J J M, .j44 F Q I K J M,
  .j44 F Q I K J O, .j44 F Q I K M O, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L M O, .j44 F Q I M J O, .j35 F Q G I K L, .j35 F Q G I K M,
  .j35 F Q G J K L, .j44 F R G K J M, .j44 F R G L M Q, .j44 F R I L J M, .j44 F R J K M O, .j44 F R M O K M, .j44 F S G L K M, .j44 F S G L M R
]
private def sp56 : List (OrigSpec) := [
  .j44 F S G L O R, .j44 F S I L J R, .j44 F S I L K O, .j44 F S I L M R, .j44 F S I L O R, .j44 F S I M O R, .j44 F S I Q M R, .j44 F S K M O R,
  .j35 F S G I K M, .j35 F S G I K Q, .j35 F S G K O R, .j35 F S G K Q R, .j35 F S G L M Q, .j35 F S G L Q R, .j35 F S G M Q R, .j35 F T G J K L,
  .j35 F T G L M S, .j35 F T G L Q S, .j44 G M I L J K, .j44 G O I J J M, .j44 G O I K J M, .j44 G O I K K M, .j44 G O I L K M, .j44 G O I L L M,
  .j44 G Q I J J O, .j44 G Q I J M O, .j44 G Q I K J O, .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M
]
private def sp57 : List (OrigSpec) := [
  .j44 G Q I L M O, .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q J K M O, .j44 G Q L M I K, .j44 G Q L M K O, .j35 G Q I J K L, .j35 G Q L I K M,
  .j35 G Q L I M O, .j35 G Q L J M O, .j35 G Q L K M O, .j44 G R L Q J M, .j44 G R O Q J M, .j44 G S I K O R, .j44 G S I L J K, .j44 G S I L J M,
  .j44 G S I L J R, .j44 G S I L K M, .j44 G S I L K O, .j44 G S I L K Q, .j44 G S I L K R, .j44 G S I L M Q, .j44 G S I L M R, .j44 G S I L O Q,
  .j44 G S I L O R, .j44 G S I M O Q, .j44 G S I M O R, .j44 G S I Q J R, .j44 G S I Q M R, .j44 G S J K O R, .j44 G S J M O R, .j44 G S J Q M R
]
private def sp58 : List (OrigSpec) := [
  .j44 G S K L O R, .j44 G S K M O Q, .j44 G S K M O R, .j44 G S K Q J R, .j44 G S O Q J R, .j35 G S L I K M, .j35 G S L I K Q, .j35 G S L I M Q,
  .j35 G S L I O R, .j35 G S L I Q R, .j35 G S L K M Q, .j35 G S L K M R, .j35 G S L K O R, .j35 G S L K Q R, .j35 G S L M Q R, .j35 G S Q I K M,
  .j35 G S Q K O R, .j35 G T I J K L, .j35 G T L I M S, .j35 G T L I Q S, .j35 G T L J K L, .j35 G T L K M S, .j35 G T L K Q S, .j35 G T L M Q S,
  .j35 G T Q I K L, .j35 G T Q L M S, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J L M, .j44 I Q K M J O, .j44 I Q K O J M, .j44 I Q L M J K
]
private def sp59 : List (OrigSpec) := [
  .j44 I Q L M J O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J M O, .j44 I R K Q J M, .j44 I R L Q J M, .j44 I R O Q J M, .j35 I R L J K M,
  .j35 I R O J K L, .j44 I S K M O R, .j44 I S K Q J M, .j44 I S K Q J R, .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S M O J R, .j44 I S M Q J R,
  .j44 I S M Q O R, .j44 I S O Q J R, .j35 I S K M Q R, .j35 I S L J K L, .j35 I S L J K M, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J L M,
  .j35 I S L J L Q, .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M Q, .j35 I S L K M R
]
private def sp60 : List (OrigSpec) := [
  .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S L O Q R, .j44 I T L S J M, .j44 I T L S K M, .j44 I T L S O R,
  .j44 I T L S Q R, .j44 I T M S Q R, .j44 I T O S Q R, .j44 I T Q S M R, .j44 I T Q S O R, .j44 I T R S J K, .j35 I T L J K L, .j35 I T L J M S,
  .j35 I T L J Q S, .j35 I T L K M S, .j35 I T L K Q S, .j35 I T L M Q S, .j35 I T Q J K L, .j44 J R M O K M, .j44 J R M Q K L, .j44 J R M Q K M,
  .j44 J R O Q K L, .j44 J S K M O R, .j44 J S K Q M R, .j44 J S K Q O R, .j44 J S L Q O R, .j44 J S M Q O R, .j44 J S O Q M R, .j44 J T K M Q R
]
private def sp61 : List (OrigSpec) := [
  .j44 J T K S Q R, .j44 J T L S Q R, .j44 J T M S O R, .j44 J T M S Q R, .j44 J T Q S O R, .j44 J T R S K L, .j44 K Q L M M O, .j44 K S L M O R,
  .j44 K S L O O R, .j44 K S L Q M R, .j44 K S L Q O R, .j44 K S M O O R, .j44 K S M Q O R, .j44 K S M R O R, .j35 K S L M O Q, .j35 K S L M O R,
  .j35 K S L O Q R, .j44 K T L S M R, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T Q S O R, .j35 K T L M O R,
  .j35 K T L M O S, .j35 K T L M Q S, .j35 K T L O Q R, .j35 K T L O Q S, .j35 K T L O R S, .j35 L S Q M O R, .j44 L T Q S O R, .j35 L T Q O R S
]
private def sp62 : List (OrigSpec) := [
  .j35 L T S M Q R, .j35 M S Q O Q R, .j44 M T Q S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k F S K,k F S Q,k J I M,k F Q S,k J Q O,k E B G,k D O E,k F E E]), ([N L M Q,N D E K,N E K O,P K L T,N F K O,N O Q R,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k D D S,k F Q G,k F R E,k J L R,k E J I,k E J Q,k E K E,k J O I,k J K T,k A A R,k B T E,k B O G,k F L J,k E A R,k E E S,k E I G,k D S M,k E S G,k F L F,k D M B,k D M E,k E B T,k J I T,k F I O,k I R Q,k F M T,k E G B,k D B S,k D L J,k B G A,k G O T,k E M A,k J B S,k D A S,k E O J,k F G B,k D I Q,k D O M,k F M I]),
  ([P F I K,P A D E,P K L T],[k A A A,k A A B,k A A D,k A A S,k B E O,k B L S,k F R E,k A A R,k J B S,k B L R,k F L L,k F M I,k A L J,k D K S,k D S K,k E R L]), ([N F J M,P E J M,N F I K,P E I K,P R S T,N M Q R,N J M O],[k A A D,k A A O,k A A Q,k A A S,k E F T,k E F S,k E G S,k F S J,k J R D,k J K K,k E E O,k J O O,k F Q K]),
  ([P F I L,P E I K,N E G L,P R S T,N D E J,P I J M,N D E K,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k J R E,k A K I,k A S M,k B L S,k I B J,k D A O,k J I M,k F Q M,k F Q S,k F R G,k F R Q,k J Q O,k D M G,k B E Q,k B L R,k D D O,k D M B,k D A M,k B K T,k E T S,k J L R,k J R F,k A R R,k B F O,k F I O,k J R G,k F S F,k E A L,k F S O,k A F R,k A Q M,k D F O,k D K E,k D O M,k D F F,k J Q S,k D D G,k E Q F,k F G B,k F A K,k F M O,k D D F,k D A S,k D B B,k J O L,k F L Q,k G O T,k G Q A,k D F Q,k E G B,k E G L,k I I I,k J J D,k B L Q,k F A R,k B A L,k B L O,k J R I,k E Q S,k B F R,k G D L,k G J S,k F R T,k J O O]), ([P E I K,N A B D,N D E K,N E G L,P E J O,N D E F,P R S T,N D E J,P I J M],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k A A S,k A K I,k J R E,k J R J,k B L S,k J Q O,k B F L,k E E T,k J B E,k B L R,k E F F,k J Q S,k D L I,k F I O,k F Q I,k J O L,k B O J,k E F A,k F S A,k I I F,k I I G,k I I I,k D Q O,k E G B,k G I S,k G O K,k D A S]),
  ([N F G I,N D E F,N D E K,P R S T,P E G T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R E,k B L S,k B D A,k E B M,k E B O,k E D A,k J I M,k B S T,k F Q S,k F R G,k F R Q,k F S I,k J Q O,k J K D,k B L R,k E D K,k F S F,k B S S,k D D S,k B G Q,k E B T,k J L R,k B I M,k J I E,k B S D,k D L F,k F A L,k F J M,k F M T,k B R R,k G A G,k D D G,k D L J,k J Q S,k D O A,k E Q K,k E M A,k E S B,k F R I,k J R K,k J O L,k D M E,k B O J,k E S G,k A Q O,k E A S,k I J D,k J B E,k F S A,k E G B,k D L I,k G O T,k I I F,k D A S,k D Q O,k G J E]), ([P D E G,N J K M,P K L T,P A D E,P E G I],[k A A A,k A A B,k E R R,k F A T,k J I A,k G A L,k E A D]),
  ([P F G I,N D E K,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A S,k J R E,k B S T,k F Q S,k F S I,k J O I,k J Q O,k J K D,k A A R,k B S S,k D D S,k B O G,k F Q G,k J L R,k G K T,k G O R,k B S D,k F S D,k F L F,k D T S,k E E G,k B R R,k E I G,k J F J,k J Q S,k F S M,k F S B,k B S G,k J O L,k B Q Q,k B S I,k B O J,k J R M,k B A S,k E I I,k D L T,k G M E,k F B E,k I J B,k E E E,k G E I,k E S G,k J D T,k G K Q,k E K S,k E D J,k J D E,k F O K,k D F A]), ([N D E K,P R S T],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k J R O,k B L S,k F Q S,k F S I,k J Q O,k B L R,k D D S,k E B T,k J R G,k F A L,k D S T,k G A G,k F T K,k D M O,k J R L,k I R R]),
  ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k J R E,k J R Q,k B L S,k J I M,k B S T,k F S I,k J O I,k J Q O,k A A R,k B L R,k J O J,k B S S,k B O G,k J K I,k F E E,k F K O,k J L R,k B T L,k F S D,k A T A,k B A E,k E B F,k E B I,k B O M,k D J K,k D M Q,k F S M,k J Q S,k A E B,k G E T,k B S G,k F S B,k F G M,k F J M,k B Q Q,k E B J,k G R E,k D T S,k E B T,k B O I,k E E G,k F L F,k I J B,k J F J,k D L T,k F D E,k G F B,k J I A,k E A D]), ([P D E G,P E G I,P K L T],[k A A A,k A A B,k A A K,k A A L,k F K O,k F D E,k G F B,k J I A,k E A E]),
  ([P D E K,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k B L S,k F A T,k F K O,k J L R,k F E E,k B Q D,k B S T,k J O I,k J K D,k J K T,k A A R,k B L R,k B A E,k E B F,k B S S,k B O G,k A T A,k B A F,k D J O,k D M R,k J K G,k A T B,k E B B,k A E E,k G A K,k G E T,k J O T,k F G R,k F J M,k G R L,k I A O,k D T S,k E B T,k E E G,k E E J,k J R S,k F L F,k I O A,k A I F,k A J G,k J F J,k D D M,k I D J,k F L S,k D L T,k F T M,k E D K,k I J B,k E R A,k G F D,k B O J,k G J L,k D B B,k J Q Q,k I A L,k E E E,k E G O,k I F F,k J F G,k D J F]), ([N D E G,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k J R T,k B L S,k B Q G,k F A T,k F K O,k F Q G,k J L R,k J M E,k D L J,k J O I,k J K D,k J K T,k A A R,k J O F,k B L R,k J L Q,k B O G,k A I F,k F M T,k B O L,k E B T,k E I E,k F L F,k J O T,k E I G,k J E T,k J F J,k D L M,k D L T,k F O K,k E D K,k G F D,k G K Q,k A K D,k A K I,k F D S,k F E B,k G R E,k I D J,k I M I,k D F L,k E E G,k E E J,k F T O,k I J B,k I O A,k E R A,k B O J,k G J L,k J O L,k J Q Q,k I K O,k E E E,k D M O,k I F F,k G A K,k D J F,k D B B,k J F G,k I A L,k E G O]),
  ([N E I L,N D E F,N O Q R,P J R S,P E J O,N I L Q,P E F L],[k A A I,k A A S,k I J D,k A Q O,k E G B,k J B A,k I F J,k D L B]), ([N B D F,N G K M,N I L Q,N M O R,N D E K,N E K O,N D G K,P I J M,N A B D],[k A A A,k A A B,k A A G,k A A S,k D O E,k D A S,k D B B,k J K D,k G M O,k G Q A,k J O T,k E F S,k E G L,k J J D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P B D F,N J K M,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k J R T,k J S A,k B L S,k J L R,k J K D,k J K T,k A A R,k J O F,k D O B,k A J L,k J R S,k B L R,k B S E,k I R O,k D T S,k B L J,k F F A,k F J M,k F D M,k D S K,k G F A,k I O L,k D O T,k D D S,k F M L,k J B S,k J R G,k E R L,k D O M,k D L B,k F G B,k J B A]), ([N M O R,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R T,k J S A,k B L S,k B S G,k J K D,k J K T,k D O B,k A J L,k J R S,k B L R,k B S I,k B S E,k I R O,k D T M,k D T S,k B Q K,k B L J,k F J M,k J I J,k J S E,k F D M,k G E T,k F D L,k I O L,k D M M,k B A S,k D O E,k I K K,k I R R,k J O T,k J O L,k E M A,k B O J,k D A S,k D B B,k G M F,k G Q A,k E F S,k E G L,k J J D]),
  ([P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k J R T,k J S A,k J S F,k B L S,k F M B,k J L R,k J O I,k J K D,k J K T,k J O F,k D O B,k A J L,k J R S,k D A F,k B L R,k B O G,k B S E,k J O S,k I R O,k D T O,k D T S,k D A E,k D O D,k B L B,k B L J,k J K O,k F A L,k F J M,k J I J,k F D J,k F D M,k G E T,k F D L,k I O K,k I O L,k D M O,k D O A,k D D S,k D O E,k I K K,k I R R,k J R G,k J O T,k B S A,k J O L,k E M A,k B F J,k D O M,k D S T,k E E O,k B O J,k D B I,k B F K,k F T K,k F G M,k D L F,k J S B,k E S G,k D M E,k I D D,k I K J,k F R R,k J O O,k E E S,k F G B,k D A S,k G O T,k E G B,k J I T,k F R S,k F R T,k B S J,k B T D,k D S A,k I O G]), ([N E G I,P I Q T,N K M O,P E K M,P M R S,P E F J,P E F I,N F J O,P E I K,P I L T,P J O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k B L S,k D L J,k D T O,k D T T,k J O I,k B O O,k B L R,k J K O,k B J O,k B O G,k E G E,k B J M,k B J T,k B K A,k J I T,k F D J,k F D L,k F D M,k I B F,k I O K,k E E O,k I D D,k I K J,k F R S,k J O O,k B S J,k F R T,k E E R,k J Q G,k I O G]),
  ([N Q S T,P L M Q,P L S T,P I K M,P D F O,N K M R,N F J K,N D E K,N O Q S,P O R T],[k A A A,k A A G,k A A K,k A A Q,k A A S,k E F K,k E G R,k J Q G,k G S I,k J K F,k E F O,k G T M,k B S J,k I R L,k F R A,k F E R,k G M L]), ([P I J O,P J K M,P I L T,P B F G,P E G I,P I K M,P E I K,P M Q S,P D F O,N K M R,N F J K,N D E K,N F J O,P J O Q],[k A A A,k A A E,k A A L,k A A O,k A A Q,k A A S,k F Q M,k J O I,k B O Q,k J K M,k J K O,k B O G,k E G E,k J I T,k J S J,k F K T,k F R B,k G I M,k I E E,k I E I,k E B T,k G E S,k F J E,k E D K,k J D B]),
  ([N F J K,P I K M,P I L T,P B F G,P E G I,N E L O,P E I K,P D F O,N K M R,N D E K,N F J O,P J O Q,N I L Q,N K M O],[k A A A,k A A D,k A A E,k A A O,k A A Q,k A A S,k E F K,k A K I,k J O I,k J J B,k B O G,k J O O,k J S K,k D M B,k E B O,k I E I,k F J E,k B B I,k E I G]), ([P I K M,N K M R,P J O Q,P I L T,N K M O,P E I K,P E G I,P A D E,P D F J,P B F G,N E L O,P D F O,N I L Q,N D E K,N F J O],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k J S L,k A S M,k F Q M,k J O I,k B O Q,k G L L,k A K M,k E S L,k E S O,k A I M,k I E E,k I Q R,k I E D,k E B T,k E I T,k J M K,k F J E,k F J F,k J D R,k E D O]),
  ([N I K M,P E G I,P E K M,P J O Q,P I O Q,N I M O,P A D E,P L S T,P L Q S,P D F I,N K M O],[k A A A,k A A B,k A A D,k A A O,k A A S,k E E O,k E I D,k B L S,k A A R,k B L R,k F L D,k G L K,k E B O,k E D D,k E S M,k E S O,k J I Q,k I L M,k I L O,k I R I,k E D G,k J J T]), ([P I L T,P J O Q,N K M O,P E I K,P A D E,P D F J,P B F G,N E L O,P D F O,N I L Q,N D E K,N F J O,P M R S,P I O Q,N I M O,P D F I,P E F I],[k A A A,k A A B,k A A O,k A A Q,k A A S,k B O K,k A K I,k D O D,k J J A,k B O Q,k A I I,k J O L,k D L A,k J S I,k J S O,k F Q L,k J S M]),
  ([P G I K,P L M Q,P L S T,P D F O,N K M R,P I K M,N D E K,N O Q S,P O R T,P A F J,P E G I],[k A A B,k A A O,k A A Q,k F O B,k I E E,k J O O,k F A B,k F R B,k G B S,k J S J]), ([N F J K,N J O R,N D E I,P J O Q,P F G I,P L M Q,N I L T,P B D L,N I L Q,P I K M,P L S T,P D F O,N K M R,N D E K,N O Q S,P O R T,N K M O],[k A A A,k A A O,k A A Q,k A A S,k E F K,k J S J,k A A R,k J J B,k J O O,k F I D,k F R B,k J M D,k G O D,k I E I,k J E B,k G K Q,k E D O]),
  ([P I J O,P L S T,P I K M,P E I K,P E F G,P A D E,P D F J,N I L T,P B D L,N I L Q,P J O Q,P D F O,N K M R,N D E K,N K M O,P E G I,N F J O],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k A T E,k E S F,k J J A,k F Q M,k J O I,k J O Q,k J K M,k J K O,k A A R,k J O L,k B O G,k D F R,k D T F,k E G E,k J I T,k J S R,k E B T,k J S S,k G L L,k E S K,k E S M,k E S O,k I D S,k I E D,k I M D,k I M E,k I R B,k G K Q,k E K L,k E D O,k B O S,k J E B]), ([P F J K,P J O R,P E I K,P I K M,P A D E,P L S T,P D F J],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k E S F,k G L L,k J O I,k J K O,k E S O,k E S L,k D M B,k I Q R,k I E I,k J M K]),
  ([P L S T,P E G I,N K M O,P E I K,P I K M,P A D E,P D F J,N F I J,P E F G,N I L T,P B D L,N I L Q,P J O Q,P D F O,N K M R,N D E K,N E L O,N F J O],[k A A A,k A A D,k A A E,k A A O,k A A Q,k A A S,k E S F,k J S T,k J O I,k A A R,k D M B,k E B O,k E E L,k B O G,k J T A,k E F J,k I E I,k B B I,k E S L,k E I G,k G L G]), ([N Q R T,N D I K,P D F O,N O Q R,N J K Q],[k A A G,k A A S,k E G Q,k E K Q,k G T G,k J L A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P E G I,P I K M,P D F O,N O Q R,P E I K,N A B D,N K M O,P A D E,N F I O,N F J O,P D F J,N F I J,P E F G,N I L T,P B D L,N I L Q,N K M R,N D E K,N E L O],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A S,k A R K,k E S F,k E G B,k J J A,k J O I,k J K D,k A A R,k A J L,k J T B,k J O L,k E I K,k J L G,k J Q B,k E F G,k E G E,k F O I,k J K O,k B I K,k D M B,k E B O,k D L L,k G L G,k E S L,k E S M,k I E I,k I M B,k I M E,k E I T,k J M K,k E K L,k F L G,k D F J,k F T D,k F G O,k J T D,k J M S,k J Q T,k E D Q,k I K B]), ([P F J K,P E J O,P J O Q,P D E G,P L M Q,P E F J,P I K M,P G I K,P A D E,P L S T,P L Q S,P A F J,P D F J],[k A A B,k A A G,k A A K,k A B R,k G B K,k G L L,k G L S,k E S K,k E T B,k E T D,k I E D,k J E I,k E K L,k E R B,k J G R,k G I E,k I I Q]),
  ([P I K M,P A D E,N I L Q,P D F O,N D E K,N K M O,P D F J,N F J O,N O Q R,P E I K,N A B D,N F I O,N F I J,P E F G,N I L T,P B D L,N E L O,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A S,k E G B,k A K I,k A M B,k F Q L,k A S M,k J J A,k F Q M,k J O I,k J K D,k A I I,k J T E,k A K M,k J O L,k B O G,k D L A,k D L J,k D T O,k D T S,k J I T,k J K M,k J K O,k D F R,k D O A,k E G E,k J Q B,k J T F,k E F J,k J S J,k J J B,k J O O,k F B D,k F R T,k G D S,k I D D,k I I Q,k E S B,k J I I]), ([N E K O,P E I K,N D E K,P D F I,N I L Q,P D F O,P D F J,N O Q R,P M O R,N A B D,N A B F,N B E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A S,k J R R,k A K I,k A L D,k D D S,k G O S,k G O T,k G L A,k B L S,k J J A,k D O B,k J I M,k D A F,k J K D,k J L B,k A A R,k A I K,k A I T,k A L B,k E F F,k E G B,k B L R,k J O L,k B A O,k D A E,k J O S,k G O R,k A O Q,k D O D,k A Q J,k D D D,k D B K,k J S Q,k J T G,k E E O,k E I D,k G L K,k I B F,k F J D,k E S M,k E B O,k E B R,k I L D,k J I Q,k J K O,k B A T,k B G M,k E G E,k E G G,k J Q B,k J J M,k E S O,k J S O,k I R I,k I R L,k D L J,k J R B,k A J J,k E S B,k D R M,k J I G]),
  ([N I K M,P E K O,N A B D,P M O Q,N O Q R,P D F J,N K M O,P L Q S,P D F I,P B F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k D G A,k D K O,k D R T,k E E O,k E I D,k E K O,k F E I,k I R K,k J O I,k J K D,k A A R,k A D K,k A G L,k A O A,k B E O,k G K T,k G A R,k F J J,k G L L,k D F G,k E B O,k B G R,k F E L,k F E Q,k F E R,k J K O,k I K F,k I M O,k J Q B,k F I G,k E G E,k B G G,k G R Q,k I A E,k I A D,k E L D,k B T O,k J Q T,k B T Q,k E J T,k E L A,k F G S,k A F F,k G A M,k D B I,k E D S,k A M M,k F L T,k A M S]), ([N J O Q,N L S T,P I K M,P E I K,P E K O,P L Q S,P D F J,N F K O,N O Q R],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k E G B,k E G K,k E L D,k A S M,k J O I,k B G A,k F E D,k G L L,k A I M,k F E L,k F E Q,k I E D,k I K F,k I M E,k J Q T,k E K L]),
  ([P F J O,P J O Q,P D F J,P E F J,P L Q S,N F K O],[k A A B,k A A K,k I L J,k B G A,k F E Q,k G L L]), ([N L S T,P I K M,N I L Q,P D F O,N D E K,P D F J,N K M O,N O Q R,P E I K,N A B D,N F I J,P M R S,N F K O,P E K O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k A K I,k F Q L,k A T F,k A S M,k J J A,k B B E,k J O I,k B O Q,k E F B,k E I K,k J K D,k A A R,k A K M,k J O L,k B B D,k J Q B,k A I M,k J T K,k F E S,k J T L,k B E T,k E G E,k J K O,k A S T,k B I L,k D F M,k D Q R,k D T O,k E B O,k B I K,k G A Q,k A J A,k G L G,k A I F,k A L F,k F E L,k J T E,k I E I,k F T F,k E I T,k D F J,k F L G]),
  ([N E L M,N K M R,P D F O,P L S T,P I K M,N D E K,P A F J,P J K M,N F J O,P E J K,P J O Q,P M O R,N B E I,N D E I,P K O Q,P E K O],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k I E I,k I R K,k J O I,k J K T,k A A R,k D B S,k F E R,k B O G,k D J I,k G K Q,k E O T,k D O F,k E D K,k F R R,k J D B,k I D D,k G L G,k A G A,k E B T,k D J D,k I E E]), ([P E I K,P D F O,N D E K,P M O R,N I L Q,N O Q R,N F K O,P D F J,N A B D,P D F I,N A B F,N B E F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A K I,k D A B,k E G K,k J T I,k A S M,k G L A,k J J A,k D A F,k J O I,k J K D,k A A R,k F I Q,k I R K,k D D E,k J O L,k D A E,k B O G,k J O S,k A G B,k J T J,k F Q L,k J T M,k F E R,k G L L,k B G A,k D F Q,k E F J,k E G B,k J J B,k J T O,k J O O,k F Q T,k E I G,k G L G,k E B O,k J I T,k J K M,k J K O,k F R B,k E G E,k J S J]),
  ([P E L M,P D E I],[k A A E,k A A K,k A A O,k A A Q,k A A S,k J O I,k F E L,k I O B,k A K K]), ([N D E L,P E F G,P I K M,P M O R,N I L Q,P G O Q,P D F J,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A Q,k A A S,k A K K,k J T R,k G L L,k F S G,k J O I,k J K T,k A A R,k I J B,k D D T,k D O F,k E F J,k B O G,k F B A,k I D L,k G E E,k D M O,k G A G,k G E D,k E B T,k G L G,k J D B,k J F J,k E A E,k D L T,k G A L]),
  ([N G I L,N J M Q,P G O Q,P J K M,P D E I,P A D E,P M O R,N D I K],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A S,k J O I,k J F J,k J K T,k A A R,k B O G,k G R E,k E I G,k J D B,k D F L,k F B A,k E A E,k E D K,k G D T,k G E E,k G E B,k G A L,k E J F,k D L T,k J L D,k I J L]), ([N E I M,N I L T,N F J K,P I J M,N K M S,N G J M,N D E G,N O Q R,N I M Q,P E G K,P G O Q,P E F O],[k A A O,k I J K,k I J L,k I J I,k A Q I,k D L T,k E G Q,k J F R,k J G B,k J L S,k I D R,k J Q F,k E E A]),
  ([N G J K,N F J K,P D E I,P I J M,N K M S,N O Q R,P G O Q,P E F O,P A D E,N J M Q,P G I L,P E F G],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J T R,k B I G,k B K J,k E A E,k E D K,k J O I,k A A R,k B K I,k E R S,k B D A,k I B L,k I D T,k D L Q,k F L F,k I D S,k G B E,k E J F,k J L D,k K A A,k E S I,k G I F,k E I O,k E R E]), ([N D E G,N F J K,P I K M,P D F O,N K M R,N D E K,P M Q S,P J O Q,N F J O,P E F G,P D E I,P G I L,N E L Q,P I O Q,P D E L,N E G J],[k A A A,k A A B,k A A O,k A A Q,k A A S,k A J E,k J T R,k A J Q,k D D K,k D L L,k J K D,k J K T,k I L O,k I E E,k I E F,k A R S,k B I K,k E B T,k E S G,k J I T,k J K M,k J K O,k I D S,k E G E,k J E B,k J Q B,k J M D,k J S J])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K M,P A D E,P I K M,P D E I,P D F O,N D E K,N F J O,P E F G,P I O Q,P D E L,N O Q R,P E F O,P M O R,N D I K,P E F J,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A S,k E S F,k J T R,k E G B,k B L T,k J J B,k J J A,k D A F,k J O I,k J K D,k J K E,k J K T,k J L B,k I E D,k J O O,k J O L,k D A E,k B O G,k I F A,k J K K,k E S M,k B S O,k E E G,k J T T,k K A B,k I E G,k K A D,k E R Q,k D T O,k D T S,k E A B,k J I T,k J K M,k J K O,k E G E,k J Q B,k J S J,k F B D,k F R L,k G D T,k G E D,k I J M,k G A G,k D O A]), ([N E G I,P D E G,P J O Q,P F J K,P E F J,P I K M,P A D E,P L Q S,P D F J,N D E J,N F J O],[k A A B,k A A D,k A A E,k A A O,k A A Q,k A A S,k I B B,k F L O,k D T O,k J O I,k J K O,k B O G,k D F R,k D O A,k E G E,k J I T,k J Q B,k J T F]),
  ([P D E G,N J K M,N I L Q,P J O Q,P E F J,P I K M,P A D E,P D F J,N F J O,N K M O,N D E K],[k A A A,k A A B,k A A O,k A A Q,k A A S,k A B R,k D S D,k E F J,k E I T,k A J J,k J J A,k A K L,k E T A,k D R L,k J O L,k K A F,k E R Q,k J D R,k J F A,k D R J,k J M K]), ([N G I L,P I K M,N I L T,N J K M,N F G J,N F G O,P G J M,N I L Q,P J O Q],[k A A O,k A A S,k J D R,k J E S,k J F J,k E D O,k E E I,k J M K,k J O B,k J M A]),
  ([P J O R,P G J M,P D E L,P Q R T,N F G J,N J K M,P I K M,P D E I,N D E G,N I L T,P E K M,N E I J,N G I O,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k B K G,k B Q E,k A E D,k A E L,k F D R,k J M K,k J K D,k J K O,k J K T,k A A R,k J M O,k F G K,k A E K,k B O B,k I M T,k J M A,k B I K,k E A O,k F E Q,k G R A,k B O A,k B M E,k D L L,k J O T,k F D T,k F I L,k I L R,k E E G,k J M Q,k J K R,k E K L,k J L D,k I J J,k I J L,k E D Q,k D B R,k J O A,k J O D,k E O T,k I Q F]), ([N A B D,P D F J,P M O R,N I L Q,N D E K,N O Q R,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k A B E,k D A Q,k D A R,k D A T,k D B D,k J J A,k A D O,k J K D,k J K T,k F L R,k J O L,k A B G,k J O S,k J T Q,k B Q J,k D O D,k A K G,k A S O,k A T I,k D M E,k E A M,k G R E,k G R F,k A T G,k E A T,k J T R,k D D D,k D E Q,k E E G,k D E R,k E G B,k A L D,k D D S,k J T S,k A I T,k E S M,k K A E,k D S D,k E F J,k E I T,k K A G,k A K L,k I B O,k I L G,k F J F,k A J B,k A J E,k G K S,k E S G,k J T D,k E D L,k G Q B,k I E E,k K A J,k E B T,k B G M,k D O A,k E D O,k E G E,k I D S,k I K S,k E G G,k I J A,k I F E,k J Q B,k J E B,k D L M,k E S O,k J L D,k J F M,k E K L,k E S J,k I L T,k I R I,k E D S,k J R B,k I K M,k J M B,k J G D]),
  ([N J K M,N J O R,P D F J,P E F G,N I L Q,N D E K,N K M O,N I M O,P D F I,P M R S,N O Q R,P E G I,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k D O D,k D S D,k E F J,k E I T,k A O T,k J J A,k E I A,k A B B,k J K D,k J K T,k A K L,k E O A,k G L L,k F M D,k J O L,k A B A,k A I M,k D I J,k A E L,k E M I,k E M K,k I B O,k A M G,k I R J,k I R K,k E M B,k G O S,k G O T,k D M E,k E F F,k D K G,k E G B,k E G E,k A G J,k J Q B,k J S Q,k J S O,k J S T]), ([P D E L,N I L T,P E F G,N O Q R,P M O R,N I L Q,N D E K,N J O R,P E G I,P D F J,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k B R I,k A O T,k K A K,k E I A,k A D O,k A E L,k J O I,k J K D,k J K T,k J L B,k E G T,k E L B,k F M F,k A B B,k E M G,k E M K,k B O G,k E O D,k J O S,k A L S,k A B A,k I R K,k D O D,k K A L,k G O S,k G O T,k I R J,k B M A,k G O F,k E F F,k B G M,k D I S,k E G B,k E G E,k I E E,k B G L,k J I T,k J K M,k J Q B,k E B T,k D G O,k D J B,k J S S,k A K D,k K A E]),
  ([N I L T,N J O R,N O Q R,N D E G,N I L Q,N D E K,N B D F,P M O R,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A Q,k A A S,k D L J,k E I A,k B Q S,k J O I,k J K D,k J K T,k A A R,k B O G,k J O S,k A I F,k A O T,k K A M,k F M F,k G L L,k B E M,k B G B,k B G D,k D F Q,k E F J,k J A O,k E E O,k E G B,k E G E,k B G L,k B Q Q,k J J B,k J I T,k J K M,k J Q B,k D G O,k J O O,k J S J,k J S R,k F R B,k J M D,k D Q S,k G M G,k I E I,k G M I,k B E I,k J E B,k E E G,k E D O,k J T S,k G K Q]), ([P D E I,P J K M,N J M Q,P M O R,N O Q R,P E G I,P I L T,P E F G,P A B D,N D E K],[k A A I,k A A K,k A K D,k A B B,k E M B,k E M E,k A B A,k I F I,k I S A,k E E G,k J T T]),
  ([N J O R,N D E G,N B D F,N O Q R,P D F J,P M O R,N D E K,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k J S G,k B R I,k K A K,k K A O,k D L J,k E I A,k B Q S,k J O I,k J K D,k J K T,k J L B,k A A R,k E G T,k E L B,k B M Q,k B O Q,k B O G,k J O S,k A I F,k A O T,k F M F,k A L S,k K A L,k B M A,k B Q Q,k J J B,k J O O,k J K K,k K A Q,k D M E,k D M J,k A Q L,k A T L,k A S A,k F M R,k A T T,k F Q D,k E M L,k G L L,k B G A,k B G D,k E G B,k E G E,k B G L,k J I T,k J K M,k D G O,k J S J,k J S K,k F R B,k D K D,k G M G]), ([P E L M,P F G I,P M O R],[k A A E,k A A K,k A A O,k A A Q,k A A S,k F Q T,k J O I,k A A R,k B O G,k F E L,k E I G,k G L G]),
  ([N D E I,P J O R,P D F J,P A B D,N K M O,N E L M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k B L S,k J K O,k J K T,k A A R,k B L R,k D M B,k E B O,k D M E,k I E I,k F L D,k E F J,k J M K,k E I D,k G L L,k I Q R,k E M K]), ([N D E G,P D F J,N O Q R,N I L Q,N D E K,P M O R,N B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k K A K,k K A R,k J K D,k J K T,k A A R,k J K O,k J O S,k B I L,k E B O,k B J G,k K A S,k D L R,k K A T,k A K D,k E M B,k G R E,k A R S,k E E G,k J F J,k I J B,k D L T]),
  ([P D F J,P M O R,N D E K,N B D F,N O Q R,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k K A K,k K B A,k B L S,k A D O,k D A F,k J O I,k J K D,k J K T,k E L Q,k E L R,k E L S,k E L T,k F S S,k B L R,k G E J,k D A E,k B O G,k J O S,k D T O,k D T S,k I O L,k I B A,k D O D,k J K O,k E Q G,k G O T,k B B T,k I O K,k G E T,k B G M,k D I S,k E G B,k E G E,k D I Q,k D M O,k B G L,k I B G,k J I T,k J K M,k J Q B,k I B F,k D G O,k E F J,k E E O,k I D E,k I K L,k J S J,k J O O,k F R T]), ([P Q S T,P G O Q,P M Q S,P A B D,N E L M,P G I L,N F G K,P I K M,N E L T,P E I K,P A G L,P A B L,P E I M,P L Q S],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k D A L,k I S J,k F Q Q,k B T S,k F Q M,k J O I,k D A K,k B T Q,k E R E,k F A O,k I S E,k I D D,k E L R,k I S B,k D L J,k J G O,k I E E,k D F K,k D K B,k D Q S,k E B T,k E M Q,k G B M,k G I O,k E T F,k E I M,k J F L,k D I B,k G S T,k G T R,k G D M,k F B B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E G I,N F G K,N K M S,P E I M,N E L T,N E L S,P G O Q,N Q S T,N O Q R,N I M Q,P G J K,P G J O,P E F G,N E L M,P I K M,P E I K],[k A A O,k A A Q,k I E E,k A R K,k F Q M,k E B T,k I D S,k J E A,k J E B,k E K R,k E L D,k E L E,k I Q J,k J F K,k E E A,k I S E,k J Q F]), ([N E L M,P I J O,P E I K,N O Q R,P M Q S,P I K M,P A B D,P E I M,P G J K,P G J O,P E F G,P L Q S,P G K M,P D J K,P J K M,P E F I],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k A T M,k I E A,k E O B,k G M L,k A Q L,k I E B,k J O I,k J K E,k J K O,k J D B,k A E L,k E M K,k E M L,k G B B,k G D A,k F M R,k D I J,k E O D,k I R A,k B E A,k E E G,k K B D,k K B E,k D L J,k E L R,k I D D,k F A M,k F A O,k G T S,k I K E,k E L D,k E E R,k J Q F]),
  ([P D E G,N Q S T,N K M S,P E I K,N O Q R,N F I K,P I J O,P E L M,P M Q S,P A B D],[k A A A,k A A E,k A A K,k A A O,k A A Q,k A A S,k E L T,k E M A,k J O I,k I O M,k B O G,k I R S,k J I S,k J I T,k E K R,k E L D,k I O G,k J Q F,k E E R]), ([P M S T,P E G L,P D F K,P A B D,P B D G,P F K M,P E L M],[k A A E,k A A O,k A A Q,k J O I,k F A D,k F O T,k G B O,k G M Q]),
  ([N J O Q,P E G I,P G I K,N F I K,N K M S,N M S T,N Q S T,N O Q R],[k A A L,k E L D,k B Q R,k J Q F,k E K R,k E E R,k F O F]), ([N Q S T,P E L M,P F K M,P D F K,P A B D,P M Q S,P I J O,P G I K,N F I K,N K M S,N O Q R,P D J K,P E I K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K B G,k E E M,k D A J,k E M G,k J O I,k D L J,k G L F,k B S O,k G L M,k B O G,k B S G,k D G Q,k F Q T,k K B I,k K B J,k J I T,k F A B,k F O S,k G B O,k D R O]),
  ([N J O R,P F K M,P A B D,P D F K,P D J K,P M Q S,N O Q R,P E I K,P D F I,P M O R,P E I M,P G J K,P E F G,P L Q S,P G K M,P J K M,P E F I,N F G J],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k E D O,k B M B,k E I A,k J I L,k F Q M,k J O I,k J K E,k B M A,k B O G,k K B F,k E M G,k F Q T,k K A S,k G L K,k E E S,k E B T,k G L M,k K B K,k D G Q,k D A L,k D A K,k I R S,k K B I,k E M A,k G L E]), ([N I J O,P F J O,N F I J],[k B F A,k B F B]),
  ([P M S T,N L M O,P D J K,P A B D,P B D G,P E L M],[k A A B,k A A E,k A A K,k A A O,k A A Q,k J O I,k F A D,k I R S,k G B O,k E M A,k D R O,k G L F,k F O T]), ([P E L M,P Q S T,P D J K,P A B D,P D F I,P L Q S,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k B T S,k K A S,k B L S,k B A M,k E M G,k F Q T,k J O I,k J K T,k B T Q,k B L R,k F Q R,k B B K,k E B T,k B T G,k G L K,k B B Q,k G L M,k E E O,k B B L,k D G Q,k K B O,k D A K,k B B R,k D A L,k B B J,k J O O,k I R T,k F O B,k E M A,k D L J]),
  ([N E G L,P K M Q,P E I K,N K M O,P A B D,P E F I,P D J K],[k A A A,k A A B,k A A K,k B L S,k G L F,k B L R,k E L S,k I B F,k I K J,k E E O]), ([P I K M,P K M S,N K M O,P G K L,P L Q S,N E L M,P E G I,P K M Q,P E I K],[k A A K,k A A O,k A A Q,k A A S,k F O D,k I M E,k F Q M,k B O J,k A A R,k F E Q,k E B T,k G L J,k G L G,k E D S,k J D S]),
  ([N M S T,P Q S T,N D E K,N K M O,P D F I,N I M O,P A B D,P G K L,N E L M,P E F I,P D J K,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k D A K,k D O D,k B L S,k J J A,k J O M,k J K T,k A A R,k D A L,k B L R,k J O L,k D A D,k J O O,k J R A,k B A T,k I J E,k J J B,k E M B,k E K M,k D M E,k K B R,k E L R,k D L J,k K B S,k E E O,k E I D,k G L K,k F L D,k E M J,k E M K,k E M L,k I L D,k I R K,k I S I,k G O S,k J J Q,k E F F,k E D G,k I L O]), ([N I K M,P E G I,N O Q R,P D F I,N D E K,P M S T,P A B D,P L Q S,N K M O],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k D O D,k E E O,k E I D,k B L S,k A A R,k B L R,k G K T,k G L K,k E M J,k E M K,k E M L,k I R K,k I S G,k G O S,k J J K,k E F F,k E D G,k I L O]),
  ([P E I K,P G O Q,P A B D,P I K M,P Q S T,N E L M,N D E G,N E L T,N G I M,P M S T,N E L Q,P E K M],[k A A G,k A A K,k A A O,k A A Q,k A T E,k B I S,k I M E,k F Q M,k I S E,k J O O,k D Q S,k J F L,k B O T,k I S J,k D L T,k E I M,k I K D,k F B B,k G D M,k G E A,k G S T,k F T I,k D I B]), ([N E I L,P E G K,P E F G,P G K L,N K M O],[k A A E,k A A O,k A A Q,k A A S,k I B M,k J O I,k E D S,k B O G,k I D K])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D E L,N E L Q,N D E K,P A B D,P I K M,P Q S T,N E L M,N D E G,P E I K,N G I M,P M S T,N O Q R,P E K M],[k A A K,k A A O,k A A Q,k A A S,k E M K,k E M L,k A A R,k I R K,k K D B,k G O R,k E E G]), ([N D E L,N G K O,P A B D,P D G I,N E L M,P E I K,P I K M,P M O R,P G K L],[k A A O,k A A S,k D O F,k F Q J,k A A R,k F B A,k G L J,k G E A,k E D S,k F T I,k G M J,k D G T]),
  ([N D E G,P Q S T,P A B D,N D E K,N E L M,P M S T,N O Q R,P L Q S,P M O R,P G K L,P E F G,P D F I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k D L J,k J K D,k J K T,k J O S,k D O D,k K D A,k I E E,k B J B,k D Q S,k E B T,k B J A,k I D S,k D L Q,k K D D,k E M B,k D M E,k K D F,k E M J,k K D E]), ([N G L M,P G I K,P I K M,P A B D,P M O R,N E G L],[k A A K,k A A O,k A A Q,k E A J,k I D D,k F R K,k F B A,k D M E,k G E D,k F T J]),
  ([P Q S T,P A B D,P M O R,P E F I,N D E K,N O Q R,P G K L,P E F G,P D F I,P D J K,N I L Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A S,k B L S,k J J A,k J O I,k J K D,k J K T,k J L B,k B L R,k J O L,k J O S,k K B Q,k K B T,k K D G,k E L Q,k E L R,k D T S,k I B F,k E E O,k K D I,k F A O,k F R R,k G D A,k D O F]), ([N E I L,P E O Q,N Q S T,P E J O,N I L Q],[k A A S,k I J D,k I O D,k E L E]),
  ([N D E L,P I K M,N E L M,P A B D,P M O R,P G K L,N Q S T,P E J O,N I L Q,N O Q R,N D E K],[k A A D,k A A O,k A A Q,k A A S,k D O F,k G M K,k J K T,k F R R,k A O G,k A O F,k A L A,k D O I,k K D K,k A K K,k D M E,k I D D,k A J O,k D L J,k A R K,k I E E,k F O O,k D Q S,k K D F]), ([N G I K,P G O Q,N Q S T,P G J O,N I M Q,N D L M,P E F G,N E L M,N E L S,N E L T,P E I M,N O Q R,P G J K,P I K M,P E I K],[k A A O,k A A Q,k A A S,k A R M,k I Q R,k F Q M,k A A R,k A R Q,k E B T,k K B E,k G O D,k G O E,k J E B,k J G A,k E L E]),
  ([P I K M,N E L M,P I J O,N O Q R,P A B D,P G J K,P G J O,P E F G,P D J K,P E F I,N Q S T,P E J O,N I L Q,N D E K,P M O R,P G K L],[k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k I E B,k E K F,k K D L,k F S G,k J O I,k J K T,k J L B,k A A R,k A E L,k E M J,k E M K,k E M L,k G D A,k E O D,k I R K,k A L D,k G O R,k D O I,k E E G,k K D K,k E M B,k D M E,k D M J,k I M E,k I Q R,k E L K,k I R A,k K D M,k B D B,k I E E,k E D S,k D L J,k K B F,k E L R,k E K M,k I D D,k F A O]), ([N I K M,P A B D,N O Q R,P G K L,P G J O,N K M O,N Q S T,P D F I,N D E K,P L Q S,N I M O,P E F I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k E E O,k E I D,k E J S,k D O D,k B L S,k A A R,k B L R,k G K T,k G L K,k I B F,k E B O,k E D D,k E M J,k E M K,k E L R,k I R K,k D L J,k G O S,k I L M,k I Q A,k K D A,k E K I,k D A G,k I R I,k E F I,k J I Q,k E L D,k E L E,k J L K,k B Q B,k E D I,k I Q D]),
  ([P E G I,P A B D,N J O R,P D J K,P E I K,N O Q R,P D F K,P D F I,P M O R,P E I M,P G J K,P E F G,P L Q S,P G K M,P E F I,N F G J,N M S T,P I K M,P G I K],[k A A O,k A A Q,k F O B,k F O D,k J O O,k E G J,k E K M,k K B L]), ([P M O R,N D E K,N B D F,N I L Q,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k K B B,k B L S,k J J A,k A D O,k J O I,k J K D,k J K T,k J L B,k A A R,k A E R,k D A S,k D G I,k B L R,k J O L,k B O G,k J K I,k J O S,k A L L,k A L O,k A E E,k D I G,k A B B,k A E T,k D R G,k D R I,k B B T,k D I L,k B K B,k D G F,k D I Q,k K B M,k K D J,k J K O,k D J Q,k D K M,k K D Q,k K D O,k A T O,k E M G,k E O R,k F Q T,k J T R,k K A S,k G L J,k G L K,k D M E,k E B T,k E D S,k B F J,k G L M,k B F I,k D G Q,k D G K,k K B O,k K D R,k D J D,k D L J,k A G A,k E L T,k K B R,k I O F,k E L K,k K B G]),
  ([P M Q S,N Q S T,N F I K,P K M O,N B D F,N O Q R,N D E K,N E G S,P E I K,N M Q R,P K M S,P I J M],[k A A A,k A A B,k A A O,k A A Q,k A A S,k D A I,k B S L,k B S F,k I O L,k J K D,k J K K,k I O G,k I O K,k J O S,k D S G,k E F T,k A K T,k G Q F,k G M F,k D O G,k E K S,k D G I,k I O O,k I T T,k E L E]), ([N J O Q,P J M Q,N F I K,N E K O,N D E K,N B D F,N O Q R],[k A A O,k A A Q,k A A S,k B R A,k E G B,k J K T,k G O T,k I T B,k D G G]),
  ([N Q S T,P E I K,N E G S,N F I K,P I J M,N I L Q,P I J O,N D E K,N B D F,N O Q R],[k A A A,k A A O,k A A Q,k A A S,k K D S,k A S M,k B S T,k I O L,k J K O,k B S G,k B T T,k A K M,k B S S,k B S I,k D O A,k B S M,k K D T,k E L A,k K E A,k I O I,k E L M,k J J D,k E F S,k E K T,k I T S,k J Q G,k I O G]), ([P J O Q,N E L Q,N J O R,P A B D,P G I L,P L Q S,P Q S T,P E J O,N E G L],[k A A D,k A A K,k I I I,k F A R,k A D J,k G D A,k G A F,k G S Q,k D I J])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E I K,P A B D,N E G L,N E G Q,N O Q R,N D E K,N F I K,N B D F,P G I L,P E J O,N E G T,N E G S,P I J M,N I L Q,P I J O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k K D S,k K E B,k J J A,k D O B,k A B B,k I O J,k I O L,k B S G,k B T T,k J O L,k A L D,k B A O,k B S I,k I R T,k A L E,k B A S,k K E D,k A K T,k D S I,k K E A,k D O G,k A O M,k D S G,k A O I,k G Q F,k E K S,k E Q A,k I I K,k A G G,k F A R,k G D A,k G D B,k G S S,k A F J,k D I K]), ([P A B D,P G I K,N B D F,N O Q R,N I L Q,N D E K,P G I L,P I J M,P I J O,P E F I,P D E G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k K D S,k B L S,k E L R,k E L S,k E L T,k E M A,k F S S,k F R K,k J K O,k B S G,k B T T,k B L R,k I O L,k B S I,k E Q G,k I B F,k B A S,k B M S,k G E T,k A K T,k D O A,k D O G,k K E E,k D M D,k E M B,k I J D,k I J G,k K E A,k E K S,k D S G,k G Q F]),
  ([N J O Q,P D E G,N E I J,P D F J,N D E K,N F K O,N O Q R],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A J J,k D S I,k E G B,k A O K,k B G A,k G Q Q,k A K L,k J G O,k A I M,k F D I,k I B G]), ([N J M Q,P A D G,P L Q S,P K M O,P D F J,N D G K,N F K M,P J O Q,N M Q R],[k A A B,k B R D,k E F T,k B F R,k G M O,k G L S,k J E L,k E T B]),
  ([P F J M,N F G L,P L Q S,P D F J,P J M Q,P A D G,N F K M],[k A A B,k I T K,k B F R,k E T B,k G L S]), ([N E G L,P B D I,N D E K,P D F M,N O Q R,N O Q S,P I J M,N I L Q,N M O R,P D F J,P J M Q,P A D G,N F K M,P E F L],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A S,k A Q F,k B L S,k J J A,k E K O,k J K T,k B L R,k J O L,k K E J,k E F S,k J J D,k E G L,k E L M,k G Q A,k G R G,k I I J,k G G J,k F K J]),
  ([N E G I,N D E K,N I L Q,N B D F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k E A A,k K D S,k J J A,k A R J,k D J D,k D L J,k D T M,k D T O,k D O B,k A D O,k J K T,k A A R,k B S G,k B T T,k J O L,k A R I,k E A E,k A D S,k A J J,k D T S,k B S I,k F L G,k F G I,k A M R,k B B T,k A M M,k D E E,k D I Q,k K E F,k D A S,k D A T,k D B B,k D B I,k A I Q,k A L R,k F L R,k A Q R,k B E A,k B G S,k K E G,k E E G,k B D S,k J K M,k K E I,k F D K,k E E E,k K E K,k F D I,k J G O,k A S L,k B L D,k J S D]), ([N E L Q,N D I K,P A B D,P J O Q,N J O R,P G J O,P E G I,P G I K],[k A A E,k I L S,k I L L,k D R S,k G T K,k E T J,k D I J,k G A A]),
  ([P B D I,P E I L,N I L Q,P J O Q,P A B D,N E I J,N J O R,P Q S T,P G J O,P E G I,P G I K],[k A A A,k A A B,k A A O,k A A Q,k A S R,k A R R,k A R O,k J J A,k B L R,k F O O,k J O L,k E M T,k F Q B,k A M Q,k K E M,k D G T,k F A G,k A D F,k G B O,k G A B,k G T E,k D I J]), ([P G I L,P B D G,P I J M,P J M S,P L Q R,P Q S T,P A B D,P E G I,P J O Q,N D G K,N J O R,N B I J,N I L Q,N E I J,P E G L],[k A A D,k A A G,k A A O,k A A Q,k A A S,k E M Q,k A R S,k F Q A,k J K T,k A M O,k D Q S,k D R J,k A R O,k K E O,k A F E,k D I J,k G T B,k G T E,k F O R,k G B O,k J J L,k F A F,k I L L]),
  ([N G I L,P A B D,N E I J,N I L Q,P G O Q,N J O R,N D E G,P J O Q],[k A A K,k A A O,k A A S,k J D R,k J F J,k A A R,k E D O,k D L T,k G K Q,k I J B,k E M B]), ([N G I K,N D G J,P A B D,P G I L,P J M O],[k A A O,k A A Q,k A A S,k J K T,k D Q S,k J D E,k E M Q,k D G R]),
  ([P I J M,N E K O,N I L Q,P E G L,P A D G,P J M O,N B D F,N F J O,N D E K,P J O Q,N O Q R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A S,k J R R,k B M G,k I G F,k J J D,k K E L,k B L S,k B Q I,k A A R,k J K M,k J K O,k E G L,k B L R,k G O R,k E L M,k B G M,k G Q A,k E E G,k E G G,k D B B,k D G M,k G G O,k E L Q,k B G I,k K E R,k B R L,k J J F,k A R S,k B I M,k E M B,k G K Q,k E D J,k E T A,k K E S,k E S S,k D G Q,k E M S,k K E Q]), ([P A B D,N E L Q,P G O Q,N I J M,P A D G,P E I L,P G I L,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k B L T,k B L S,k B I J,k D F T,k D Q Q,k E B M,k E M B,k B S T,k A A R,k B L R,k B I I,k A D A,k E M Q,k D M A,k D M D,k B S S,k G L G,k E T E,k D G R,k I M B,k E M K,k D I D,k E T A,k I Q Q,k I Q T,k E M T,k E J B,k J F Q,k B O D,k D I B,k G T J]),
  ([N G J K,N I L T,P O R T,P G M R,P M R S,P E F G,N E L Q,P G M O,P M O Q],[k A A A,k A A D,k A A L,k A A Q,k A A S,k J E D,k J D K,k E D K,k J K F,k I K T,k J Q G,k J F S,k J L T]), ([P G I L,N E K O,N O Q R,N D E K,N M O R,N B D F,N I J M,P A D G,P J M O,P J O Q,P L Q S,N G J M,P E G L,P E G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k J R R,k D D S,k A R S,k D Q Q,k E B M,k E G T,k F D A,k B Q J,k J K D,k A A R,k E S T,k D L K,k B A S,k A I F,k G K T,k G L G,k G O R,k G M E,k E S M,k E E G,k E E E,k I L S,k K F A,k D B B,k G Q A,k B I D,k E G L,k E G M,k E G O,k I M A,k J D K,k J D M,k J Q B,k D L S,k J K Q,k E S O,k K F B,k E T A,k I L Q,k D R J,k D R K,k J M L,k I Q G,k J M B,k J O E])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E K O,P A D G,N I L Q,P E G L,N B D F,N D E K,N O Q R,P J O Q,N F J O,N F J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K D S,k K E L,k J J A,k D O B,k A A R,k B S G,k E F S,k J O L,k B A O,k G O R,k B S I,k K E T,k E E G,k B A S,k B I J,k D Q Q,k G M E,k B I I,k E E E,k K F D,k E I I,k J D T,k J F J,k E G L,k G Q A,k D B B,k E L Q,k D L T,k I J B,k E M B,k D M A,k E T O,k F T I,k D G R,k D I B,k E T A,k G E F,k G E G,k G S K,k F A F,k F A A,k I M B,k E J B]), ([N E L Q,P D G O,N D E L,N O Q R],[k A A I,k A A S,k G S O,k E K E,k A A R,k E E G,k B B M,k G Q G]),
  ([N G J K,P A B D,N O Q R,N I L Q,N D E L,N A E J,P A B G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k B I F,k B L S,k G L Q,k J J A,k G A I,k B Q D,k D K L,k D R G,k E D K,k J O I,k J K T,k A A R,k E I B,k J O L,k D F D,k F T S,k A J F,k G A J,k B D A,k B O G,k A L L,k E M O,k G L I,k J K J,k B A E,k G L G,k E J D,k A K R,k B J F,k J F J,k K B A,k D I B,k E I L,k K F F,k B M R,k F A F,k G B R,k D I E,k G R E,k G B Q,k E E G,k G T L]), ([N G I L,N D G J,N A E I,P A B D,N I L Q,P J O Q],[k D R B,k J D R,k F T I,k D G S]),
  ([P A B D,N G K O,P J M O,P E G I,N I L Q,P E G L,N B D F,P J O Q,N O Q R,P A D G,N A E I,N A E J,P D F J,P E L S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k A B F,k B L S,k J J A,k E M K,k B S T,k J K D,k A A R,k B L R,k J O L,k G L L,k K F G,k B S S,k B D J,k E Q I,k E T A,k B S D,k J K G,k E D R,k A G M,k K F I,k B R R,k B G D,k G L G,k K E S,k E G G,k E B M,k E B O,k E S S,k J J D,k J K M,k J K O,k D G Q,k E G L,k E L M,k E M S,k F Q B,k G Q R,k D G M,k B G I,k B R L,k J J F,k K E Q,k I G J,k F A E,k G B O,k G B T,k G T E,k G A F,k D I J]), ([N F G I,P B D I,P A D G,N B E K,P E L S,P D F M,N G K O,N O Q R,P J O Q,P J M O,N I L Q],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k B L S,k J J A,k E B M,k E B O,k J K T,k B L R,k J O L,k J J D,k J K M,k E G L,k E L M,k G Q R,k G R G,k B T S,k G A O,k G F O,k B T Q,k E O T]),
  ([N D G J,P G I L,N M O R,P J O Q,N A E G,P E L S,P J M O,P D F M,P A D G,N B E K,N G K O,N O Q R,N I L Q,N A B D],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k A B O,k B L S,k J J A,k A M M,k J K D,k J K T,k A A R,k B L R,k J O L,k D B I,k A B T,k K F K,k F A I,k G L G,k J D E,k E S M,k E S O,k D F A,k J Q B,k I L S,k E G M,k G Q O]), ([P G I L,P D F M,N M O R,P J O Q,P E L S,P A D G,N A E I,N A E G,P J M O,N B E K,N G K O,N O Q R,N I L Q,N A B D],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A S,k A B O,k K F L,k J J A,k B I G,k B Q I,k J K D,k A A R,k A M O,k E T A,k G A D,k J O L,k A D B,k E D J,k E T E,k G L I,k E S M,k E S O,k I M D,k J Q B,k G R B,k E G M]),
  ([P A D G,N F J M,N O Q R,P J O Q,N B D F,P E G L,P D F J,N D E K,N I L Q],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k K B B,k K E L,k B L S,k J J A,k A D O,k B S T,k J O I,k J K T,k A A R,k B S G,k E F S,k B L R,k J O L,k D I R,k B S S,k B O G,k B S I,k B Q I,k J K G,k B M S,k B F S,k D G J,k F L R,k J T L,k K F E,k A T G,k E T T,k F I Q,k I M J,k I R K,k A T I,k A D G,k A D E,k A G B,k A R K,k A D D,k F O O,k K F J,k D B B,k K F M,k D Q T,k E I K,k F T B,k F T E,k E O T,k G F O,k G M S,k G R G,k E E E,k E G L,k J D T]), ([P M O Q,N G I L,N M O R,N I L Q,N D E K,P J M O],[k A A A,k A A B,k A A K,k A A L,k A A S,k E I I,k J D T,k J J D,k B Q J,k A A R,k E E E,k G M E,k G M R,k I M G,k G L Q,k F E O]),
  ([N A B D,P L Q R,P D G O,N O Q R,P L S T,N D E K,P F M O,N B D F],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k B T K,k D B B,k B L S,k J K T,k G Q A,k B L R,k G R G,k I R K,k F E R,k G L Q,k G Q I,k D B I,k F I T,k G F O]), ([P D I K,N F G M,P B F J,N D I J,P F G J,N A E L,P A B D],[k A A A,k A A B,k B L S,k B L R,k E M T,k G B R,k G E Q,k F T R,k D D B]),
  ([P E L Q,P D G O,N I L Q,N O Q R,P A B D,P G M O,P D G J,P D F J,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k I M Q,k F A F,k F L B,k J K T,k A A R,k E M M,k G L L,k G L O,k G L Q,k G R R,k D K F,k E D K,k K F S,k D I F,k G R E,k G B Q,k E E G,k G T L]), ([P F G J,N E L Q,N K Q R,N D E I],[k A A A,k A A B,k A A S,k A A R,k F L G,k G K Q,k E J B,k I M B]),
  ([N G I L,P J M O,N D E K,N O Q R,P D F J,N B D F,N I L Q,N A D G,P J O Q],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k E I I,k K B B,k J D R,k B Q I,k E I K,k J F J,k A A R,k K F Q,k B K I,k D E G,k D E L,k E G L,k E J L,k D E J,k K F R,k A J J,k A B B,k K F T,k D L T,k A B A,k K F F,k A B S,k A E L,k E M K,k E M L,k E T G,k E O F,k I R K,k G O R,k E E G,k G S K,k I A T,k I J B,k I R L,k E L M,k E M B,k I S I,k K G A,k E D J,k E D O,k I A G,k J M M]), ([N D I K,P Q R T,P E I K,N E L T,N F G J,N B D G,P G O Q,N E L S,N D L Q,N D E K,N D E G,P G I L,P A B D,P J M O,P D G K],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A K I,k A M Q,k A O B,k E D K,k I R K,k K E S,k A K A,k E T A,k G Q D,k I A G,k A J I,k E D O,k I Q E,k J M M,k I Q S,k G T I,k G T J,k E D Q,k D E L,k J M T,k J E Q,k I S D])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D G J,P Q R T,P E I K,N E L T,N B D G,N F G J,N D E K,P G O Q,N E L S,N D L Q,N D E J],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k A J I,k B L S,k E D K,k I R K,k B L R,k E T A,k I A G,k I Q E,k G Q D,k D F J,k E D O,k J K O,k J M M,k E B O,k I Q S,k F A I,k E I F,k I R L,k G S J,k G S K,k E D Q,k D E L,k J M T,k J E Q,k I S D]), ([P Q R T,N E L S,P J O Q,N D E K,P D G I,N D L Q,P G I L,P A B D,P J M O,P E I K,N E L T,N F G J,P G O Q,N D E J,N D E G,P D G K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k E M Q,k B L S,k I R K,k K G D,k K G E,k B L R,k G Q F,k A F A,k A M L,k D G R,k K E S,k E M T,k D I I,k J D D,k I A F,k D I D,k J K O,k J J E,k D I J,k I R L,k G S L]),
  ([P D E L,N F G J,N D E I,P J M O,N I L Q,N O Q R,P J O Q,N D E K,P D G I,P G I L,P A B D,N E L Q,P G O Q,N D E J,N D E G,P D G K,N M O R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A J Q,k J J A,k A E L,k E M K,k E M L,k G B B,k E D K,k J K T,k J O L,k I R K,k A M T,k D M E,k E O E,k I Q L,k G Q F,k E O A,k K G F,k A F G,k D S J,k E L L,k D I K,k E R G,k J E K,k J J D,k G S G,k D J T,k E B M,k I R F,k G K K,k E I S]), ([N D E L,P D G I,P G I L],[k A A A,k A A B,k A A O,k A A Q,k A A S,k B L S,k J K T,k A A R,k B L R,k G L G,k G L M,k E B T]),
  ([N D G J,N F G J,N I L Q,N O Q R,P J O Q,N D E K,P G I L,P J M O,P G O Q,N D E G,P D G K,N M O R,P E G K,N A D G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A J G,k D E F,k B L S,k J J A,k D E E,k J K T,k B L R,k J O L,k K G I,k J D E,k F E Q,k A M Q,k F G G,k A K D,k D B E,k K G G]), ([P A B D,N F G J,N I L Q,N O Q R,P J O Q,N D E K,P D G I,P G I L,P J M O,P G O Q,N D E J,N D E G,P D G K,N M O R,P E I L],[k A A K,k K G I,k E M B,k E M J,k K G G]),
  ([N F G J,P G I L,N O Q R,P J O Q,N D E K,N I L Q,N D E G,P D G K,N M O R,P E I L,P E G K,N A D G,N F J O,N F J M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k B D Q,k B D K,k E F S,k J J A,k D E E,k E K E,k E D K,k E E G,k E E E,k J O L,k K G I,k A M T,k K G J,k F E M,k F E Q,k A K L,k F G I,k A J I,k K G K,k I G I,k I L S,k D B F,k D F I,k E D O,k J K O,k E B O,k G R D,k F T D,k F G K]), ([P K Q R,P E K Q,N O Q R,N M O R,P D E L,P D F M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A S,k B B G,k I R L,k J K D,k B B F,k F E R,k F E T,k J Q B,k J Q D,k E G M,k E L L,k G T T]),
  ([N B D G,P G O Q,P E F G,N D E K,N E L Q,P F G J,N O Q R,P D E L,P D F M,N M O R,N A B D],[k A A O,k A A Q,k A A S,k D B F,k D B G,k B S G,k J K T,k A A R,k G S K,k B S I,k K G M,k B M S,k K G A,k A K D,k G M S,k G R I,k E E E]), ([P D E I,P E F M,N G J K,P E F G,N E L Q,N A D G,N D E K,N M O R,N O Q R,N I L T,P I O Q],[k A A K,k A A O,k A A Q,k A A S,k J R R,k A K D,k A K I,k F E A,k B S G,k J K T,k A A R,k B S I,k A T G,k I F D,k B M S,k B I D,k E G L,k E G M,k G M S,k E G O,k E E E,k G Q E,k K F B,k D E K]),
  ([P B D G,P D F M,N M O R,N O Q R,N E L Q,P J O Q,P J M Q,P F G J,P E F G,N A D G,N D E K,N I L T,P I O Q,P D G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A S,k F M E,k A F B,k F M D,k D E E,k E K E,k B S G,k J K T,k A A R,k E J E,k F I A,k B I E,k A E S,k B B M,k B S I,k F G K,k A O S,k B M S,k A K S,k A I R,k K G Q,k D M D,k G K Q,k K G A,k I G J,k I M D,k F Q O,k G M R,k G R B,k E E E,k E G L,k J D M]), ([N A B D,P D E L,N M O R,N O Q R,N E L Q,P F G J,N D E K,P E F G,P J O Q,P J M Q,N A D G,N I L T,P I O Q,P D G K,N B D F],[k A A L,k A A O,k A A Q,k A A S,k D A Q,k D B B,k E K O,k J K T,k K G R,k K G O,k E E G,k G O R,k G R E,k B B B,k A K D,k K G M,k K G A]),
  ([N F J M,P E G L,N O Q R,P J O Q,P J M Q,N B D F,N I L Q,N D E K,P D F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k K D S,k K E L,k K F O,k J J A,k A D O,k B S T,k J K D,k J K T,k A A R,k B S G,k E F S,k D E E,k J O L,k D I R,k B S S,k B S I,k K G B,k A L G,k B S D,k B M S,k A R S,k F D A,k K G I,k F L K,k B R R,k A B Q,k A I F,k A E L,k F E Q,k B E R,k F I F,k I L J,k E F D,k B E T,k G S E,k E F F,k B I R,k D E I,k D F B,k K G L,k B B S,k F L G,k F L F,k K G S,k E M B,k E M K,k G K Q,k K G A,k I R K,k I Q Q,k I R L,k G O R,k J F Q,k E E G,k D E L,k G S K]), ([P F J M,P D F J,P J M Q,P L Q S,N D E K,N J K M],[k A A B,k A A K,k B F T,k G M T,k G L L,k A K L,k F E Q,k A I M,k I L I]),
  ([P D F J,P J O Q,N O Q R,N D E K,N I L Q,N B D F,P J M Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k K B B,k K E L,k J J A,k D O B,k E K O,k B S G,k J O L,k B S I,k B Q K,k K I A,k E F S,k K G T,k A R R,k A R T,k A S G,k I J F,k J D G,k K F Q,k D L O,k E G L,k E L Q,k G Q A,k D B B]), ([N D G K,N E L Q,P E G I,N G I O,P E G K,P A B D,P G I L,P J O Q,P D J O],[k A A K,k A A O,k A A Q,k A A S,k G S Q,k G T B,k F O O,k J K T,k E M K,k D G T,k I Q J,k E M Q,k D Q S,k D R E,k I L L,k J J Q])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N G I K,N E L T,P E I Q,P O R T,P G M R,P M R S,P E I K,N E L S,P E F G,N E L Q,P J O Q,P G J O],[k A A O,k A A Q,k J D L,k F Q M,k I Q S,k E B T,k J Q G,k I K S,k I S F,k J F O]), ([N E L Q,P F J M,P E G I,P J M Q,P E F G,P J O Q,P G J O,N M O R,N I L Q,N O Q R,N D E K,N F G J,P A B D,N D E J,P E I L,P G K L,P D J O,P I O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k J R R,k A O T,k B K R,k J D R,k G S L,k G S Q,k I L O,k B L S,k J J A,k J D J,k A B B,k E L Q,k E M B,k J K D,k J K T,k A A R,k B K O,k B K Q,k A E L,k E M K,k E M L,k B I K,k B L R,k J O L,k B M I,k E O L,k G S F,k B J A,k D M E,k I L A,k I R K,k J K O,k E O E,k I L E,k I R F,k D J E,k E O Q,k E E E,k E F D,k K I D,k G Q E,k E M S,k D G Q,k D I A,k K G G,k B R F,k B R G,k E K T,k I M F,k E L B,k J Q B,k D J M,k K I E,k E O F,k F L D,k I A F,k E D G,k E D I,k J J O,k I A S,k I S I,k J L O]),
  ([P J O Q,P J M Q,N I L Q,N O Q R,N D E K,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k K D S,k K E L,k K I B,k B L S,k J J A,k A D O,k A D R,k J O I,k J K T,k A A R,k B S G,k A E R,k D A S,k D G G,k D G I,k G E O,k B L R,k J O L,k J K I,k A L L,k A L O,k B S I,k D I G,k E L Q,k J A B,k A E T,k D R I,k B B T,k D I L,k B M S,k G L D,k G L F,k B K B,k D G F,k I T R,k K B M,k A Q O,k B M J,k J K O,k E M B,k D I J,k D K M,k D M D,k J D R,k K I F,k A R K,k E M J,k F O O,k G L G,k G L J,k G L K,k K G I,k E B S,k I S Q,k I T S,k D G Q,k A O O,k E K T,k F O F,k J Q G,k F A G,k F Q B,k G B O,k G T D]), ([N D E L,P J M O,N B D F,P F J K,P D F I],[k A A A,k A A B,k A A O,k A A Q,k A A S,k B L S,k G L L,k J K T,k B L R,k D G G,k G L K,k I T B]),
  ([P G I K,P J M R,N K Q R,P E G I,N E L Q],[k A A A,k A A B,k A A D,k A A S,k I L L,k B L S,k A A R,k J J E,k B L R,k E B M,k F L D]), ([N F J M,N F G J,P J M O,P E G I,N E L Q,N J K Q,P Q R T,P K M R,P F J O,N D E K,N B D F],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k D G G,k B G B,k B Q J,k J K D,k J K T,k G O T,k G L L,k B M S,k G R F,k I M O,k I R K,k B T O,k E M K,k F E R,k B T Q,k J Q A,k J Q D,k E K R,k E G A,k K I J,k E B S,k E I F,k J D E,k F G Q,k D F I,k F T D]),
  ([P J M Q,N D E K,N O Q R,N B D F,N I L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K D S,k K E L,k K I G,k B L S,k J J A,k E K E,k A D O,k J K T,k A A R,k B S G,k B Q R,k B R A,k B R B,k E G B,k E J G,k E L D,k J M J,k B L R,k J O L,k E J L,k B G B,k B K J,k B R R,k F L G,k B B T,k D I L,k D G F,k K I I,k A E L,k F E M,k F E Q,k F I F,k I G G,k K I K,k B D L,k G S D,k J D E,k D A S,k F L D,k E M K,k I S O,k I R K,k I L O,k G O S,k E F F]), ([P A B D,N F G I,P E G I,N D E I,N D E K,N M O R,N I K Q,N A E G,N E L Q,N O Q R,P D J M,P D F I,P M R S,P D E L],[k A A G,k A A K,k A A O,k A A Q,k A L K,k E M K,k E M L,k B S G,k I R K,k I R J,k G O S,k G Q F,k G M E,k E F F,k E K S,k E K T,k E E E,k I L O,k I M A,k E D G,k G D G,k J J Q,k D I K,k G S G,k G S M,k I R F,k I S I,k E D I,k J L O,k I Q D]),
  ([P D F J,N D L O,N E L Q,N O Q R,N D E K,P F J M,P K M O],[k G M F,k G S D,k I M G,k E K S]), ([N F G I,P A B D,P E G I,N D E K,N M O R,N D E I,N E L Q,N O Q R,P D J M,P D F I,P M R S,P D E L],[k A A A,k A A B,k A A O,k A A Q,k A A S,k B L S,k J K T,k B L R,k E B T,k E T J,k I L L,k K I M]),
  ([P D E L,N E L Q,N D E K,N O Q R,N I L Q,N B D F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k J R R,k K D S,k K E L,k K I L,k B L S,k J J A,k A E L,k J K T,k A A R,k B S G,k B T T,k B L R,k J O L,k B S I,k B R K,k B S K,k D S G,k E F T,k E J F,k J M G,k J M I,k B M S,k E L B,k B Q L,k B R R,k B K G,k F I F,k F L G,k K I O,k B B T,k D A S,k D G F,k E L Q,k E M K,k E M L,k E O E,k I R J,k I R K,k A K T,k G M E,k G Q F,k D O G,k E E E,k E K S,k I J G,k I M A,k E M B,k D L S,k D M D,k K I Q,k F L D,k I A A,k J D M,k J F O,k A T K,k I Q S,k I S F,k E K R]), ([N E L Q,N D E K,N O Q R,N B D F,N I L Q],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k A A S,k K D S,k K E L,k K I L,k K I R,k B L S,k E K E,k J K T,k A A R,k B S G,k B T T,k E L F,k B L R,k B B M,k G S R,k B S I,k D S G,k E F T,k B B I,k B M S,k G Q J,k K I O,k G M G,k E K S,k D A S,k E E E,k G S S,k I M A,k J D T,k D I K,k G L G,k G D G,k E B S,k E T J]),
  ([P Q S T,N M O R,P M O Q,N G I M,P A B D,P B D G,P G I K,P L Q S,P E L Q,P E G L],[k A A A,k A A B,k F A G,k F Q B,k B L S,k G B O,k B L R,k G T F,k G B T,k D I K,k G D J]), ([N D E K,N I L Q,N O Q R,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k K D S,k K E L,k K I L,k K I S,k B L S,k J J A,k J O I,k J K D,k J K T,k A A R,k B S G,k B T T,k A T R,k B L R,k J O L,k J K I,k B S I,k B R K,k B S K,k D G D,k E F T,k E J F,k J M I,k A T S,k F E Q,k B M S,k E L B,k B Q L,k B K L,k A D L,k B F T,k A R R,k A K K,k B K B,k G L I,k G A T,k G L L,k D M D,k G L J,k B B T,k D A S,k D G I,k A R K,k D G F,k A A T,k F O M,k G L K,k K I I,k E O S,k B D T,k D K A,k B F G,k E K S,k E E E,k E F D,k J O R,k J D T,k F O G,k G F R,k K G I,k E B S,k D G Q,k K I T,k E K R,k E L E,k F O F,k I T T]),
  ([P E L Q,P D E K,P L Q S],[k A A A,k A A B,k A A K,k A A S,k F E Q,k J K D,k A K R,k I O E]), ([N D E L,N J M O,N I L Q,P D F L,N B E F,N O Q R,P D E K],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k A A S,k A K Q,k A K R,k B L S,k G L Q,k J I M,k J O I,k J K D,k A A R,k A O I,k B A E,k B L R,k B O G,k J K I,k G O A,k G R M,k A M D,k A O D,k A S Q,k A O L,k D I M,k E E G,k A O E,k D M F,k D S F,k J O S,k J T S,k D R T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J O Q,N I M Q,P I J R,P Q S T,P I J O,N I K M,P D F J,N F K O,P L Q S,P E F J],[k A A O,k A A S,k J R R,k J S G,k J I Q,k J T L,k J K O,k J Q K,k B G M,k J J S,k E G G]), ([P F J O,P E F J,P D E K,N E L M,P M O R],[k A A A,k A A B,k A A K,k A A O,k A A S,k I F T,k J K D,k F K R,k J O S,k G I G,k I F Q]),
  ([P Q S T,P K Q S,P E I M,P E G L,P G K L,P G I M,N E L Q,P L Q S,P A B L,P I J R,P J O Q,P I J O,N I K M,P D F J,N F K O,P E F J],[k A A D,k E R I,k I M D,k K J E,k G K J,k I L M,k D B S,k D J D,k E O M,k E O O,k I I B,k J I G]), ([N I K M,N F G I,P G K L,P M O R,P L Q S,P D F J,N F K O,N A B D,P D E L,P G J O,N O Q R,P D E K,P E F I,P D F I,P I J M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k E B S,k K J B,k B M A,k B L S,k E B O,k E B R,k J O I,k J K D,k J L B,k B L R,k J K O,k F E L,k J O S,k E D D,k E A M,k E B A,k E E O,k E F J,k F D Q,k F E D,k F F T,k G L R,k I B F,k I L D,k D M J,k A I M,k D B D,k K J F,k B G M,k D F R,k E G B,k E G E,k E G G,k G B K,k I L S,k I M D,k J I Q,k J K M,k J Q B,k J J M,k A J I,k D D O,k F E F,k F E R,k K J G,k D B E,k E G R,k J R B,k F G G,k F G J,k G T A,k J G L,k E A G,k E R T,k D L J,k I F R,k I Q D,k D R E,k J L O]),
  ([N F J O,N Q S T,N D E F,P I K M,P D E K,P M O R,P I J O,N O Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k E G B,k D A F,k J O I,k J K O,k J K M,k D A E,k B O G,k B G M,k D F R,k E G E,k E G R,k J K S,k J I T,k B G L,k J Q G,k J R B,k D L I,k J K F,k J K R,k I J Q,k G I G,k E R D,k F K S,k G B K,k B S J,k E F O]), ([N E F J,P D F J,N D E F],[k A I M,k A I O]),
  ([N M Q R,N K M Q,P E F J,N E L M,N K M R,N J K Q],[k E K L,k B S J,k I E D,k E F O]), ([P G I L,P D F O,P J K M,N J M Q,P I J M,N O Q R,P D E I,N F J K,P G O Q,P E F G,N E L M,N G J O,N E G O,P E G I],[k A A A,k A A K,k A A S,k F D A,k J K E,k A J T,k D D L,k D L L,k A I T,k I E G,k K A B]),
  ([N G I L,P J K M,N E G O,P M O R],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k J O I,k J F J,k B O G,k D L T,k E I G,k J D B,k F K R,k E A E,k G I R,k G F B]), ([N F J K,N J M Q,P D E K,N B D F,P I J M,N O Q R,N E L M,P M O R,N I J O,N J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A S,k E F O,k B E O,k B I L,k D T O,k E B O,k A D O,k J K D,k A A R,k J L A,k E E M,k B I K,k J O S,k E F J,k I E I,k D J G,k D M B,k A E B,k F D Q,k F G K,k G R A,k D I O,k E E G,k I I T,k K J O,k I B K,k K J M,k E M B,k D B D]),
  ([N K M Q,N J K Q,N I L Q,P I K M,N O Q R,N J M O,N B D F,P E F J,P M O R,N I J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A S,k B Q M,k K J A,k B M F,k E J O,k B L T,k B I L,k D T O,k E B O,k E I A,k A D O,k D A F,k F S G,k A A R,k A E I,k B I K,k K A S,k F M M,k G F F,k D A E,k A E G,k K J Q,k J K S,k A Q Q,k I B O,k I B R,k I E D,k K J L,k F E D,k A G F,k E M F,k E I T,k J M K,k J L D,k D B D,k F L G,k B O B,k F E G,k B D Q,k D F J,k E D L,k B M D,k A T D,k I J S,k E E G,k F T D,k B M E,k D M J,k A K O,k D D R,k I J L,k F G O,k F D S,k A J S,k J T D,k J M A,k K A I,k D B G,k E R Q,k F G I,k D L L,k F I L,k I J J,k D B R,k D R K,k J O A,k J O D,k E O T,k I Q F]), ([P K M Q,N G J O,P E G I,P I K M,P J O Q,N I L Q,N J M O,P E F J,N Q S T,N K M R,P J O R,N K M O,P D E K],[k A A A,k A A B,k A A K,k A A S,k E K F,k J J B,k F E F,k J K R,k A A R,k K J B,k E B A,k E I T,k I M K,k E L A,k F E D,k F L G,k D D R,k E D L,k I L R,k J D Q,k D L L,k E R Q]),
  ([P I K M,N Q S T,N I L Q,N O Q R,N J M O,N B D F,P E F J,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k K J A,k J I M,k A D O,k A D R,k D A F,k F S G,k J O I,k J K T,k A A R,k G F E,k D A E,k B O G,k F L R,k J K S,k B G Q,k D G L,k K J D,k A E L,k F E L,k K J F,k E G B,k K J J,k B I L,k D T O,k E B O,k E I A,k B I K,k B J A,k K J S,k E L K,k K J R,k B Q O,k J I S,k J K F,k F I D,k E B L,k E J K,k J Q G,k G O G,k B B A,k B L F,k G R A,k G I G,k G O E,k E E I,k E R D,k D F K,k J F J,k G B I]), ([N I K M,P D F J,P L Q S,P M O R,P D E L,N O Q R,P D E K,P I J M,N B D F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k B M A,k B L S,k A D R,k G F E,k J K D,k A A R,k B L R,k K J K,k F L R,k J O S,k E F J,k E I D,k E I T,k I B R,k B I O,k F L D,k F L G,k E M F,k B I M,k E B O,k B B T,k D A R,k J K O,k A Q K,k E D O,k K J I]),
  ([P I J O,P E I L,P G I L,P Q S T,P D E K,P I K M,N G L Q,P J O Q,P L Q S,N A B D,P F J K,N D L Q,N D E J,N F J O,N F G J],[k A A B,k A A E,k A A K,k A A O,k A A Q,k A A S,k J R R,k K J B,k I A J,k J O I,k J K O,k J K T,k D B I,k B O G,k B G M,k D F R,k D O A,k E D O,k J I T,k E G G,k G B K,k I A I,k I L S,k E R I,k D B E,k A I D,k G I G,k G I L,k I J S,k A K E,k B M T,k J E I,k F D S,k D T S,k J M B,k F D A,k A J K,k D L M,k G K D,k J G D]), ([N J K M,P G I L,N I L Q,N O Q R,N J M O,N B D F,P M O R,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k K J A,k J J A,k E G S,k A D R,k J O I,k J K D,k A A R,k J O L,k K J K,k J O S,k K J B,k E B A,k E F J,k E I T,k F E D,k E S R,k G L L,k I B O,k I B R,k I L G,k F L G,k A E L,k F E L,k K K A,k E M F,k G G E,k B B T,k K J F,k K J T,k A B D,k E G B,k F I I,k F K J,k D D A,k K K B,k E B O,k E E L,k K J R,k F J E,k J M M,k B M T,k J M B])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N I J O,P G I L,P J K M,N O Q R,N B D F,N I L Q,P I K M,N J M O,P E F J,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k K J A,k K J T,k B L T,k J J B,k B I G,k B I L,k D T O,k E B O,k J O I,k A A R,k J O O,k K J R,k B K B,k B I K,k A R T,k F D A,k K A S,k B O G,k F L F,k F S E,k A S I,k A I F,k I E D,k I E I,k J I S,k J M D,k E M F,k D M B,k I E T,k F K T,k D B D,k E E G,k G I F,k K J M,k I J L]), ([P G I L,P D F J,N J M O,N B D F,N I L Q,P M O R,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K B B,k K K D,k E G S,k J I M,k A D O,k A D R,k B S T,k J O I,k J K T,k J L B,k A A R,k G F E,k J J B,k B M A,k K J K,k B S S,k B O G,k F L R,k J O O,k K J T,k K K E,k J K G,k B G Q,k J K K,k D A L,k J K O,k D G L,k D A K,k K J D,k A E L,k F E L,k F I E,k I E D,k K J F,k B G D,k E G B,k B G L,k J I T,k D G O,k D J B,k F K T,k G I G,k A T D,k B A G,k E B K,k D J L,k D M J,k D M S,k J L D,k A E B,k G E T,k G I L,k G I Q,k G R E,k D T S,k E B T,k A Q J,k E E G,k G O D,k I J L,k J E B,k K J M]),
  ([P J K M,P G O Q,N E K M,N G I L,P M O R,N I L Q],[k A A A,k K J O,k J J B,k I J R]), ([P D F J,P M O R,N J M O,N I L Q,N O Q R,N B D F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k K B B,k K K F,k B L S,k A D R,k J O I,k J K D,k J K T,k J L B,k A A R,k E D A,k J F J,k B L R,k K J K,k B O G,k J O S,k K A S,k B I O,k E I G,k K J F,k E I D,k F K R,k E G B,k G I G,k A T D,k D J L,k D M J,k A E B,k G I L,k G R E,k D F L,k E E G,k K K G,k E F J,k E I T,k I B O,k F A J,k F D S,k E D L,k K A I]),
  ([N D F J,P D E K,N B D F],[k A A B,k A A K,k A A L,k D A S,k G E O,k B Q D,k E M F,k D M R,k B A E]), ([P M O R,N I L Q,N O Q R,N B D F],[k A A A,k A A B,k A A L,k A A O,k A A S,k K D S,k J K D,k K K J,k J O S,k K K I,k B Q J]),
  ([P J O Q,P E J O,N J K Q,N E L Q,P I J O,N I L Q,N G I L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k I M D,k J D R,k B L S,k J K O,k A A R,k B L R,k E D O,k F L G,k G K Q,k E J B,k F D Q,k J L A,k I J A]), ([N J O Q,P A F G,P D F M,P L Q R,N E L S,P D E K,P E K L,P D F J,P F G I,P I O Q,N O Q S,N G J M,P E F J,N F G O,N O Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k J R R,k E G D,k B L S,k E M F,k J K T,k B D O,k B L R,k F T D,k I F B,k E D M,k F D Q,k J M R,k F T F,k G O K,k E G O,k G B F,k I R E,k E R G,k I A M,k G K F]),
  ([N F G J,N D I J,N O Q R,P D F M,N I L Q,N G I L,N M O R,N G J O,N G J M],[k A A O,k A A S,k E D O,k B D M,k J K O,k E E E,k G R B,k J D T,k E G L]), ([P G O Q,P D F M,N G I L,N O Q R,N M O R,N I L Q,N D E J,N J K Q,P D F J,N G J M,N E L S,P D E K,P E K L,P E F J,N D L Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k B J L,k E D B,k E I I,k E J E,k B L S,k E M F,k B S T,k F E I,k J F I,k J F J,k A A R,k B J R,k B L R,k B S S,k I A B,k B I O,k F E J,k D F L,k F T D,k K K M,k F G K,k J D R,k K K O,k A L M,k F A J,k F T Q,k A J F,k E J B,k D L T,k B B G,k J L A,k I I T,k E S E,k G K Q,k I G F,k I K Q,k G M R,k G R B,k E E E,k E G L,k J D M]),
  ([P F J K,N G J M,N O Q R,N I L Q,N G I L,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k J R R,k D R B,k E D B,k E I I,k E I J,k K J A,k K K K,k B F Q,k B L S,k B J I,k A D O,k A D R,k E I K,k J K T,k A A R,k A E I,k G F E,k K J B,k K K J,k B F O,k B L R,k B J G,k E I Q,k G F F,k A L G,k F I A,k F L R,k G L B,k G L L,k K J K,k A Q Q,k F L K,k A Q S,k A E L,k F E R,k I L G,k F E D,k E M F,k F I G,k D B B,k K K Q,k E E G,k B E A,k G O O,k I R G,k E E L,k K K L,k E G B,k E J G,k I F B,k B K M,k G R T,k F D Q,k B K B,k D F I,k E D M,k G O J,k F T D,k G B J,k I R D,k I R E,k E R G,k J M R,k G K F,k E G O,k I A M]), ([N D E I,P G O Q,N G I L,N O Q R,N I L Q,N B D F,N J K Q,N G J M,N E L S],[k A A A,k A A B,k A A G,k A A K,k A A L,k D M I,k K J A,k K K K,k K K R,k B L S,k B Q F,k A E I,k A K J,k K K J,k D T D,k E F O,k A S Q,k A S M,k F I B,k B A E,k F E D,k A O R,k E M F,k K K Q,k D B B]),
  ([N F G J,N G J M,N O Q R,N I L Q,N G I L,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A S,k B D M,k E A A,k K J A,k K K K,k K K R,k B L S,k E D K,k J F J,k J K D,k E E E,k B G B,k B L R,k J D O,k J E R,k J D T,k B D Q,k E G B,k E F O,k E F Q,k E G L,k E E G,k J D R,k J L A,k F E K,k E D O,k B A R,k J K O,k K K S,k A E D,k F D Q,k F G K,k I I T,k G R B,k D L T,k D B B,k E L Q]), ([N D F M,N G O R,N O Q R,N K L Q,P E G I,P D E K,N B D F],[k A A A,k A A B,k A A I,k A A K,k A A S,k D B B,k J I M,k A A R,k E L Q,k E M F,k A I F,k D L T,k I F M,k I J O,k E E G]),
  ([P A B D,P G O Q,N K L Q,N G O R,P E G I,P D E K],[k A A K,k E L Q,k E M F,k D L T,k I J O]), ([N E F M,P D F M,N D E F],[k A I R,k A I S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E K L,P E F G,N G I L,N O Q R,N M O R,P E F M,N I L Q],[k A A A,k A A B,k A A E,k A A I,k I D M,k J I M,k E E E,k I F O,k J D T,k E G L]), ([N E I K,P E F G,N G I L,N O Q R,N M O R,P E F M,N I L Q],[k A A O,k A A Q,k A A S,k B S G,k J K T,k B S I,k I F D,k B M S,k E G L,k I D G,k J D T,k E E E]),
  ([P G O Q,N G I L,N O Q R,N I L Q,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k E A A,k E D B,k E I I,k K J A,k K K K,k B L S,k J J A,k J I M,k A D O,k A D R,k B S T,k J O I,k E I K,k J F J,k J K T,k A A R,k A E I,k K K J,k B L R,k B S S,k B O G,k K L A,k K L B,k F I A,k K J K,k B I O,k J K G,k B J F,k K L D,k A B E,k A O Q,k E I L,k A B G,k D B K,k F I G,k I A B,k D E Q,k D F L,k K L E,k K L F,k F T D,k A K R,k A K F,k A S M,k F D Q,k F E R,k F E D,k F T F,k G B F,k E R G,k G K A,k G K E,k E I F,k B Q T,k K K Q,k J D E,k E F S,k E K S,k G M D,k I K R]), ([P M O Q,N D E I,N M O R,N E L Q,N I L Q,N G I L],[k A A E,k A A I,k A A S,k J D T,k E L F,k A A R,k E E E,k B O F,k G M B,k B J F,k I M F,k E I L]),
  ([P E F G,N G I L,N I L Q,N O Q R,N B D F],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k E A A,k E I J,k K J A,k K K K,k K L G,k B L S,k E I K,k J K T,k A A R,k A O T,k G F E,k K J B,k D R R,k E E G,k B L R,k F M F,k F L R,k K F F,k I F A,k I F K,k B I O,k F E R,k F D Q,k F E D,k K L I,k G O O,k E K S,k I R G,k J D E,k E E L,k K K R,k K K T,k B G A,k G K Q,k E G B,k I M D]), ([N E F G,N D E F],[k A A S,k A I G,k A A R,k A I F]),
  ([P F G J,P I J O,N E L Q,N O Q R,N D E I,N D K O],[k A A S,k A A R,k G K Q,k G R T,k I M D,k E J G]), ([P F G I,P A B L,P L Q S,P D F M,P J M R,N J O Q,N G O Q,P E I O,N E L S,N O Q R,P A F G,N A B D,N D K O],[k A A O,k A A S,k J R R,k F T D,k I R E,k A A R,k G R S,k E I Q,k I R D,k E J M,k J M R,k E R I,k E G O,k G K F,k I A M]),
  ([N E L S,N G J M,P E G I,N O Q R,P L Q S,P D F M,N G O Q,P E I O,N A B D,N D K O,P D F J,N F K O,P E F J,P G K L,N E L Q,P F G O,N D E I,P E J O],[k A A D,k A A O,k A A S,k B E A,k A J D,k I R G,k A A R,k E I A,k A I F,k K L L,k A O T,k B D Q,k D F I,k E D M,k I L J,k G B J,k K L M,k B D G,k E B M,k I L F,k J J G]), ([N G J M,N G O Q,P D E K,P G I L,N D E I,N F J M,P Q R T,P K M R,N O Q R,P D F M,P L Q S,P E I O,P D F J,N F K O,P E F J,P F G O,P E J O,N D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A K E,k D R R,k K J B,k B E A,k B E B,k B L S,k B I G,k D L J,k A T Q,k A E I,k J K D,k K F F,k B L R,k B K B,k F I A,k A T A,k E M F,k K L O,k F E R,k J Q A,k J Q B,k J Q D,k E G A,k K G A,k K I J,k D F I,k B D D,k B I T,k E I F,k G B J,k F T D,k E I R,k G K E,k I M M,k E R G]),
  ([P F G O,N F I J,P K M R,N O Q R,P J M O,P D E K,P G I L,N D E I,P Q R T,P D F M,P L Q S,P E I O,P D F J,N F K O,P E F J,P E J O,P I M O,P E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k J R R,k J S G,k K J B,k B E A,k B E B,k E G K,k B L S,k B I G,k J I M,k A E I,k F E I,k J K D,k J K T,k A A R,k I L B,k I E K,k B L R,k B K B,k I F M,k F I A,k I G B,k E S Q,k F D F,k E M F,k G F I,k D L J,k K L Q,k A B D,k I G D,k G S A,k I G E,k J D E,k J E O,k D D E,k D B E,k D L M,k F I K,k F L D,k B G J,k E G A,k F G G,k D B O,k B D G,k E D E,k E G G,k J Q A,k F J I,k J G E,k E O T,k B Q A,k J Q M,k D R F,k J L M,k I Q D]), ([N J M R,P B D G,P G O Q,N E L S,N E L Q,P G I O,P I M O,N E L O,P D F M,P F M O,P G K L,P E F M,N F G I,P D G L,P K M R,N F J M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k J R R,k I L K,k B G J,k E G A,k B L S,k E B M,k E B R,k I R K,k J K D,k J K T,k E F R,k E G G,k B L R,k J Q A,k I F D,k I G F,k F G J,k F D Q,k J G O,k D D O,k I E O,k E R T,k D L J,k G O I,k I L O,k I Q M,k J K A]),
  ([P G J M,P A B L,N I O R,P D F M,N O Q R,N G L Q,P G O Q,N E L S,N E L Q,P I M O,N E L O,P F M O,P G K L,P E F M,N F G I,P D G L,P K M R,N F J M,N A B D,P J M O,N D K O],[k A A D,k A A G,k A A S,k J R R,k E D G,k G S A,k E B M,k A M M,k D B E,k D B I,k K L S,k J E M,k J J G,k J K L,k E R G,k E G O,k G K F,k I A M]), ([N F G I,N E L S,N O Q R,N I L Q,N F G J,P G O Q,P D F M,P I M O,P F M O,P G K L,P E F M,P K M R,N F J M,P J M O,P D E K,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k J R R,k G O L,k J J A,k E B M,k J I M,k A E I,k F E I,k I R E,k J O L,k I F O,k F I A,k B A Q,k I G F,k J J J,k B B O,k E M F,k G G E,k G S B,k D D O,k B R R,k D B I,k G B F,k F K G,k G Q T,k I E R,k I Q L,k K L T,k E D M,k J J F,k J J G,k J K L,k E R G,k E G O,k G K F,k I A M]),
  ([N E L S,N F G J,P D F M,N F G O,P D E K,P D F J,P E F J,N O Q R,P E F M,N D E I,P J M O,P D F I,N I L Q,P I M O,P F M O,P G K L,P K M R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k A L Q,k E E G,k A I K,k A R G,k G O L,k B L S,k J J A,k J I M,k A E I,k I F L,k F E I,k J K T,k I O T,k I R E,k B L R,k J O L,k G R O,k I F O,k F E D,k I G B,k B E K,k B B O,k A F I,k G O Q,k K M A,k I L K,k I R G,k A L I,k A Q B,k B D F,k B D I,k F L D,k E D O,k A J A,k A S D,k E F F,k B J S,k J D E,k I Q M,k D F L,k D L K,k E D M,k E L M,k I L S,k F I I,k J M R,k K K M,k E G O,k I A Q]), ([P F G I,P G O R,P G I L,P D E K,N E L Q,P E I Q,N F G J,P E I O,N K Q R,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k B L S,k A E I,k J K T,k A A R,k B L R,k F I A,k F L D,k G R S,k E I F,k J D E,k A S E,k A T J,k D F I,k I M L,k G K A,k G B I,k E R G])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F G J,N D E I,N O Q R,P G I L,P D E K,P J M O,P E F J,N F G O,P Q R T,P K M R,P D F M,P D F J,P E F M,P D F I,N I L Q,P I M O,P F M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A K E,k G O L,k J J A,k B I G,k J I M,k A E I,k F E I,k J K D,k J O L,k B K B,k G R O,k I F O,k F I A,k I G B,k K J B,k K M B,k A K Q,k E M F,k F E R,k J L J,k J Q A,k J Q B,k J Q D,k D M L,k E G A,k E E I,k K M D,k E B M,k G S B,k I G F,k J J E,k J J F,k D B I,k D D O,k G K E,k G B F,k E R G]), ([N D E I,N I L Q,N O Q R,P J M O,P K M R,P Q R T,P I M O,P F M O,N B D F],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k D M I,k K J A,k B L S,k J J A,k A D R,k J K D,k A E I,k A K J,k G F E,k K K J,k A S Q,k J O L,k K L K,k F I A,k A S M,k F L R,k K J K,k B A E,k K J B,k K L J,k F E D,k A K R,k E M F,k D A R,k D B B,k F L K,k G O L,k G O Q,k K L D,k K L R,k K M E,k K G A,k K L L,k J Q D,k E E L,k F E R,k I R G]),
  ([N I L Q,P F M O,N B D F,N O Q R,P J M O,P K M R,P Q R T,P I M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k K J A,k K M F,k B L S,k B O E,k A D O,k A D R,k J K T,k B L R,k J I O,k K L K,k B M R,k F D Q,k K L J,k I F D,k D B M,k K L D,k D B B,k E M B,k E M F,k F T J,k A R S,k I B K,k B A E,k G B A,k E B S,k D M Q,k A B I,k G E T,k E Q G]), ([P A B D,P K L Q,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k B L S,k F A S,k F Q F,k B Q I,k J K T,k A A R,k B L R,k G A K,k D M M,k I K K,k I K O,k E L S,k E M D,k D L J,k G K Q,k F M S,k E D J,k J D E,k F O J,k D L K]),
  ([N M O Q,N B D F,N O Q R],[k A A A,k A A B,k A A O,k A A Q,k A A S,k D A B,k E G L,k E K G,k E K S,k E L L,k B L S,k J K T,k B S G,k B L R,k K M G,k B O J,k J O L,k F M A,k K M I,k D B B,k D B I,k G R G,k F G L]), ([P K L Q,P D I K,N A B D],[k A A A,k A A B,k B L S,k F M A,k B L R,k D B I,k F G L]),
  ([P F M O,N A B D,N B D F,N O Q R],[k A A K,k A A O,k A A Q,k A A S,k D B B,k K M J,k A D R,k J K T,k K L D,k G R G,k I L K,k K M K,k J O L,k B O J,k K J B,k K J A]), ([N D E I,N E L S,P M O Q,P M R S,P J M R,N M O R,N E L Q,N E I M,N I J M],[k A A A,k A A B,k A A D,k A A S,k D M A,k B L S,k E B M,k A A R,k A S O,k I M B,k B L R,k G M B,k J M L,k F L D,k E E E,k I Q S,k J D M]),
  ([P J M O,P O R T,P M R S,N E L Q,P E F G,P M O Q,N A B D,N M O R,P G I L,N F I J,N I L Q,P D F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k B R E,k D A A,k J J D,k B L S,k J K D,k J K T,k A A R,k B R B,k B E S,k B I J,k D Q Q,k D T M,k E B M,k E E K,k B L R,k J Q B,k E F D,k B I I,k K G I,k F D A,k F F B,k F L F,k F L D,k I M F,k F E R,k D L K,k K M L,k K M M,k I L S,k D F S,k F D O,k F D Q,k I D F,k A D I,k E E E,k I F F,k J D K,k J D M,k D L S,k J K Q,k K F B,k F A J,k I L Q,k E D O,k E D Q,k J M L,k I Q G,k J M B,k J O E]), ([P L Q S,N A B D,N O Q R,N B D F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k J R R,k D A Q,k D A R,k D A S,k D A T,k D B A,k K M J,k K M L,k B L S,k A D O,k A D R,k B S T,k B O J,k J K D,k F L K,k F L R,k B L R,k K J K,k K L K,k B S S,k K J A,k K K K,k D I T,k K L J,k A E I,k F E J,k K J B,k B I D,k B S G,k E G M,k B I M,k E G O,k B S I,k I M R,k J Q B,k F G T,k J K S,k K M O,k J O R,k E F S,k K J D,k B F R,k I D I,k F E R,k I B G,k F D Q,k I Q L,k G M D,k J E L,k I M F,k I R B,k I D A,k E F D,k E I L,k B O R,k F D F,k G O B,k D L J,k G M A,k D F G,k E B R,k E D G,k I M A,k I L O,k E E E,k E K J,k J K A,k B D S,k G D E,k E G G,k G B J,k I A R,k E R I,k G K G]),
  ([P D E G,P E G I,P K L Q],[k A A A,k A A B,k A A K,k A A L,k F K L,k F D D,k G F B,k J E G,k E A E]), ([N G I L,N D I K,N F J K,N F M O,N L Q S],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k J R R,k D R S,k D T T,k E F M,k J O I,k J O L,k J F J,k J K T,k A A R,k B S S,k B O G,k F Q F,k K M R,k G R E,k J K G,k B J F,k E I G,k D F L,k B G D,k J Q Q,k E G G,k B I D,k B S G,k E I L,k J E T,k E G O,k B Q Q,k B M R,k D L M,k J F G,k G M S,k F O J,k D L S,k E E E,k E D J,k I F F,k G A E,k E T Q]),
  ([N M O R,N F J K,N J M O],[k A A Q,k E F S,k B S G,k B F T,k J M F]), ([N A B D,N B D F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k D A Q,k D A S,k D A T,k K M L,k K M Q,k B L S,k B S T,k J O I,k J K D,k J K T,k F L R,k J O L,k B L R,k B S S,k B R T,k F L M,k J J A,k K M K,k J K G,k B G A,k K M S,k B G D,k B I M,k B J K,k F L E,k B J J,k E B M,k E B O,k E B T,k J K O,k F J L,k F M S,k B G L,k E G E,k G E T,k D E T,k D L J,k B I B,k J Q G,k D M O,k E T K,k F D G,k E G O,k E T R,k I K K,k J K L,k E T M,k F D L,k D F E,k J G T,k I E Q,k K M T,k J O S,k J Q Q,k D R T,k E A J,k J G S,k J I K,k J Q E]),
  ([P M O R,N B D F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k K K K,k K O A,k B L S,k A D O,k J O I,k J K T,k A A R,k B O J,k B L R,k B O G,k J O L,k J Q Q,k F R D,k E E S,k E I G,k D I Q,k F L E,k I K G,k E B T,k E L S,k F M S,k D L J]), ([P E G I,P G I L,N O Q R,N B D F],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A R T,k K O A,k K O B,k B L S,k J K T,k A A R,k A R S,k B S G,k B L R,k B S I,k A T A,k B M S,k E M F,k K J A,k B O J,k F L E,k J O L,k E B S,k F M S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N E G I,N B D F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K O A,k K O B,k B L S,k A R J,k D L J,k D T M,k D T O,k D T T,k A D O,k J O I,k J K T,k A A R,k B S G,k B L R,k E A E,k E L S,k F S S,k J K I,k D T S,k B S I,k F L G,k E Q G,k B Q K,k B B T,k G E T,k D I Q,k D M M,k D M Q,k I K K,k B A E,k J O L,k E M F,k B O J,k K E F]), ([N B D F,N O Q R],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k J S G,k K M J,k K O A,k K O B,k K O E,k A D R,k B S T,k A A R,k A B B,k B S G,k E L F,k E L Q,k K O D,k K L K,k B S I,k D R A,k E I K,k J D I,k J F B,k K L J,k B Q K,k J D G,k D L Q,k B O J,k A Q E,k J O L,k F M Q,k B S B,k K M I,k B T R,k B R J,k D K Q,k E J E,k K M T,k E L B,k A G T,k B K F,k B K K,k F L M,k J F G,k G J R,k J E G,k B K B,k K K J,k E Q D,k E M R,k F L I,k I R M,k D I A,k B D S,k G Q E,k E E E]),
  ([P K L Q,P E G I,P B D F],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A S,k B L S,k F K L,k J K T,k A A R,k B L R,k G F D,k F M S,k E D K,k E B T,k J E G,k F F E]), ([P D E I,P E G J,P Q S T,N F G J,N J K Q,P G J Q,P E I L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k B L S,k F D S,k J K T,k B L R,k F D Q,k I F E,k I I S,k E D O,k J M B,k J M M]),
  ([N D E G,N F J M,N O Q R,P B E I,P Q S T,N J K Q,P L Q S,P G J K,P G O Q,N G J M,N G O R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A S,k K O F,k B K E,k D L K,k D L T,k B K D,k B L S,k F I M,k B L G,k J K T,k A A R,k F I L,k I B Q,k B K B,k B L R,k I I R,k B L I,k A E O,k F F F,k F F R,k A G D,k F F J,k J K Q,k F G I,k B E D,k F J B,k E D S,k E D Q,k B M S,k K O I,k D M B,k D M D,k J K O,k E O Q,k D R J,k F S R,k I L S,k D E B,k E G B,k F G E,k B G A]), ([P G J K,N M O R,P E G I,N G I K,N O Q R],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k K O F,k B K D,k B S G,k B S T,k J K T,k A A R,k K O G,k B K B,k B S I,k B S S,k B J B,k E B T,k A E O,k J O L,k F F J,k J D F,k B J A,k F F B,k G E L,k F G I,k B O J,k B D T,k D S L,k B E E,k J F E,k J F J,k J D O,k E E E,k F B F,k E E G,k B E F,k J D T,k J F I,k B E L,k E G L,k E K S,k E L M,k D L I,k I S Q,k J D E,k D K T,k K O J,k F D F,k I E M,k I E O,k E G B,k D D J,k J D R,k F T G,k D R J,k E Q T,k J K O,k J M M,k G J J,k J F D,k D Q O,k I I A]),
  ([P E F G,N A D E,N I L Q,N O Q R,N E I K,N M O R,P F G I],[k A A K,k A A S,k K O F,k F B F,k A A R,k D D J,k F F B,k K L F]), ([N E F G,P J M O,N O Q R,N F I K,P B I J,N D I J,P E F J,N G O R],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k K O F,k D S R,k F K M,k E E M,k J K T,k A A R,k B R R,k G J Q,k G R E,k E R F,k G B G,k D E M,k F T T,k F K Q,k D E O,k E J L,k F F Q]),
  ([N M O R,N G I K,N O Q R,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k K O F,k K O K,k E I B,k B S G,k J K T,k A A R,k K O G,k D R G,k E D K,k B S I,k D Q S,k E B T,k J O L,k A L L,k F F G,k G F D,k B Q K,k A L G,k F F B,k G E K,k G E L,k B O J,k F G E,k E J E,k E Q T,k F F T,k J F J,k F G K,k F I M,k E I I,k D T B,k A B K,k G K Q,k K O M,k F D Q,k I F A,k K L F,k K O L,k E E G,k A Q G,k F T G,k D B Q,k D L T,k G K I,k I J B,k E R G,k G B E]), ([P K M Q,N K M O,P B D F,N I L Q,N G I L],[k A A A,k A A B,k A A S,k J D S,k J J B,k A A R,k E D S,k E I T,k F F J,k B K D,k B K B]),
  ([N G I K,P E G I,N O Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K O F,k K O O,k J O I,k J K D,k J K T,k A A R,k K O G,k D A F,k J L B,k B O G,k J O S,k B J B,k D Q S,k E B T,k J O L,k D A E,k E I D,k B J Q,k E I Q,k A L G,k F F B,k G E L,k B O J,k F G D,k E I G,k J F G,k J F J,k K O Q,k B F M,k F B A,k F K R,k J O O,k G I I,k G I M,k J F F,k B E I,k B E J,k D S Q,k D M E,k E E F,k E E G,k B E L,k F B F,k G I F,k J L D,k D L I,k I J L,k I J I,k D L T,k K J O,k D Q O,k G I E,k E F J,k G J K,k F G E,k G D R,k A M I,k F T G,k I E S,k D D I]), ([N F I K,P A B E,P B D F,P M O R,P E G I,P G I K],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k F O E,k J O I,k J K D,k D O M,k B O G,k J O S,k E E O,k I E E,k E O R,k F Q T,k G F K,k E E S]),
  ([P I K M,P A B E,P B D F,P O R T,N J K M,P E G L,P F I K,P E F I],[k A A E,k A A O,k A A Q,k A A S,k F M J,k F M K,k I E B,k J O I,k A A R,k E K K,k E K M,k E O R,k F Q T,k F O T,k G F J,k E E B]), ([P A B E,P E G O,P E G I,N O Q R,P O R T,N J K M,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A S,k J S G,k K O F,k K O R,k B L S,k J O I,k J K D,k J L B,k A A R,k J Q I,k K O G,k A R O,k B I E,k K O S,k B L R,k J Q B,k A E O,k F F A,k J O L,k F O O,k B K D,k E T J,k F F T,k I B I,k F G I,k A Q D,k E D D,k B K B,k F T A,k A M M,k K O T,k A S B,k F F J,k D B I,k D R T,k B E E,k E D S,k G F O,k E E G,k A S K,k E O R,k E O S,k E O T,k I K D,k I L T,k I Q I,k I R K,k E J T,k J J K,k F B B,k D O R,k G D O,k I L F,k G J A,k D S B]),
  ([N G O R,P M O R,N O Q R,N J K M,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k K O B,k K O R,k B L S,k B L G,k J O I,k J K D,k A A R,k B I E,k F B T,k B L R,k B L I,k J O S,k B K D,k F F F,k D L T,k E T J,k F I K,k D G B,k B K B,k B B T,k F F J,k B E E,k E E I,k K Q A,k A B J,k F S R,k G A S,k D D G,k D E A,k F F T,k E E O,k F J R,k I E E,k E K M,k F I S]), ([N F I K,P M O R,P G I K,P E G I,P B D F,N J K M],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k K O S,k J O I,k J K D,k J O S,k D G B,k E E O,k G A S,k F O D,k I E E,k E K M,k F I S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I K M,P A B E,N J K M,P B D F,P G I K,P E G I],[k A A E,k A A O,k A A Q,k A A S,k F O A,k F O D,k I E E,k B M L,k J O I,k A A R,k E K K,k E K M,k I B I,k E O R,k F Q T,k F O T,k G F J,k E E B]), ([N K M S,P G O R,P E G I,P A B E,P B E L,N D E I,N I K M,N J K M],[k A A E,k A A O,k A A Q,k E K A,k J J K,k J O I,k D M K,k B T J,k A S D,k B T I,k I Q O,k E O T]),
  ([P M O R,N J K M,P E G I,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k K O B,k K O R,k K Q B,k B L S,k J O I,k J K D,k A A R,k K O G,k A R O,k B I E,k K Q D,k B L R,k J F T,k J O S,k A E O,k F F A,k J O L,k A R L,k F F F,k E T J,k F F T,k F I K,k F F J,k F G I,k A Q D,k E B O,k F D Q,k B B T,k F T A,k E D S,k A M M,k D E A,k D B I,k F S R,k K Q E,k D R T,k G F O,k E O R,k E O S,k K Q F,k I L T,k I Q I,k E J T,k J I Q,k E O T,k E L D,k J L J,k J Q T,k D O S,k I K A]), ([N L S T,N D F J,N G K O,N F G K,N M O R,P I J M],[k A A A,k A A B,k A A Q,k A A S,k J K D,k J L F,k J Q B,k D Q F,k E K T,k I S Q]),
  ([N F J M,N E L S,N B E I,N D F I,N O Q R,N E L Q,P E F I,N A B D,P F J O,P I J M,N D F J,N D E F],[k A A O,k A M F,k D Q E,k D K T,k A M E,k J J G,k I L J,k D B J,k I L F,k D S I,k D O R,k G I T,k I R E]), ([P F I K,P B E L,P E G I,P G M O,N O Q R,P A B E,N M O R],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k J R R,k K O F,k K O R,k B E O,k B L S,k B S T,k A A R,k K O G,k A R O,k B I E,k F B T,k F G E,k B L R,k B S S,k F F A,k J O L,k A R L,k F O O,k B K D,k F F F,k A I E,k E T J,k F F T,k A Q D,k E B M,k E B O,k E O S,k E O Q,k B K B,k B B T,k F T A,k J K O,k I L D,k F F J,k D E A,k D Q I,k K Q I,k E O T,k I Q K,k K Q J,k I S Q,k J A K,k E K S,k E L B,k I M A,k A S A,k G D I,k D J M,k D Q M,k J J O,k I T G,k I Q J]),
  ([N E I O,N G I O,N D G I,N A B D,N B E I,N O Q R,N G K Q,N F G K,N F I K,N I K Q,N M O R,P E M O,P I J O],[k A A E,k A A K,k A A O,k A A S,k K O A,k D J J,k B A A,k A S S,k E E M,k J K O,k G G Q,k G E R,k F D Q,k D Q M,k D Q I,k I T G,k I T F,k E K S,k D S I,k G O M,k G I T,k D B J]), ([P B E L,P A B E,N M O R,N O Q R,P E G I,P G M O],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K O F,k K O O,k K Q K,k J K T,k A A R,k K O G,k A R O,k F B T,k B D B,k E E M,k B F J,k A E O,k F F A,k J O L,k A R L,k F O O,k E T J,k E F F,k F G G,k E B M,k E B O,k E O S,k E O Q,k F T A,k J K O,k I L L,k I L O,k E E R,k D R E,k G Q M,k F O Q,k A J R,k D O G,k K Q L,k B A D,k I R E,k B A B,k E O T,k E Q B,k J L I,k K Q I,k E G E,k G J O]),
  ([P J M O,P F J O,N O Q R,P E G L,N B E L,N I L Q,P I J M,N A B D,N D F J,N D I K,N F G K,N G K O],[k A A B,k A A G,k A A O,k A A Q,k A A S,k K O F,k D O J,k I S Q,k J K T,k G F J,k D Q E,k A O G,k G R J,k J J F,k A O F,k D B J,k F Q A,k G F Q,k I T L,k A O J,k D S I]), ([N B E L,N M O R,P E G I,N O Q R,N F K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A S,k K O F,k K O O,k E G I,k B L S,k E L F,k A A R,k K O G,k A R O,k B I E,k B L R,k J I O,k A E O,k F F A,k G F J,k J O L,k F O O,k B K D,k E T J,k G F T,k I B I,k F G I,k E B M,k E B O,k B O J,k B K B,k F T A,k G F A,k A M M,k J K O,k B D R,k G F M,k D Q B,k D B I,k D Q I,k G Q S,k B F O,k G F O,k G F L,k K Q O,k A M J,k E K S,k E K T,k D Q M,k I T G,k I T O,k F O Q,k F Q B,k D S A,k J Q G,k F O F]),
  ([P F J O,P B G I,P G I K,P L Q S,P B E L,P G M O,P E G M,P K M O,N M O R,N O Q R,N A D F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k A G O,k K O F,k B I F,k B L S,k B T M,k B G B,k A A R,k F K A,k B K D,k B L R,k F R M,k F G E,k F F F,k B K B,k D E B,k B B T,k F F J,k D E A,k I S Q,k F F T,k E K S,k E K T,k I M A,k F J A,k F J B,k B R S,k J Q G,k E E R,k F J S]), ([N J K M,P E G I,N O Q R],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k K O F,k K O R,k K Q G,k B L S,k A A R,k K O G,k A R O,k B I E,k E K K,k B L R,k A E O,k F F A,k J O L,k F O O,k B K D,k E T J,k F I K,k F G I,k E B M,k E B O,k B O J,k B L E,k B K B,k J K O,k F F J,k D R J,k B D T,k I S R,k E E E,k K Q Q,k K Q M,k A B J,k D B O,k D B Q,k F S R,k D D G,k K Q R,k D E D,k E G B,k F G E,k F O L,k I L S,k K M T,k F J B,k J J D,k E L M]),
  ([P B E L,P E G I,N O Q R],[k A A A,k A A D,k A A E,k A A O,k A A Q,k A A S,k K O F,k K O R,k K Q S,k J O I,k A A R,k B I E,k B M B,k J I L,k J K E,k B O G,k F F A,k F F F,k B M A,k F I K,k E B O,k B B T,k F O B,k I E E,k J O O,k E O R,k F I S,k F I R,k F S R,k E K D,k J I T,k D E A,k D A K,k F F T,k K B J]), ([P E G I,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A S,k K O F,k K O R,k K Q S,k K Q T,k B S T,k J O I,k A A R,k B I E,k B M B,k J I L,k J K E,k B S S,k B O G,k A E O,k F F A,k G F J,k B M A,k E T J,k G F T,k I B I,k B S M,k A E M,k F G I,k E B O,k I S K,k F O B,k I D Q,k F T A,k D D G,k G F A,k B S G,k A M M,k J O O,k A B J,k D Q A,k D B I,k K O S,k I S M,k G F O,k G F S,k B L M,k F O S,k F O T,k D D E,k B L L,k E K B,k J I T,k E Q E,k F Q E,k E L D,k I T Q,k J Q F,k D S A]),
  ([P F I K,P M O R,P Q R T,N B E L,P A B E,N F G L,N D I J,P E F G,N F I J,N E G L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k B L S,k F R F,k J O I,k J K D,k B L R,k B O G,k J O S,k I B F,k D I Q,k D K S,k A F O,k A F Q,k E O G,k E O I,k E O J,k E L O,k D B I,k G F O,k D R T,k I S L,k J A I,k J B J,k F R R,k J O O,k D J S,k D K I,k I M S,k J T R,k J B O,k J B T,k B G T,k D M E,k E K B,k J Q F,k E O K,k J B R,k D S A,k I G S]), ([P M O R,P Q R T,N B G I,P B D F,N B G L,N E G L,N B E L,P A B E,N D I J,P E F G,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k G F A,k B Q D,k J O I,k J K D,k J K T,k A A R,k D Q D,k B O G,k J O S,k G F J,k B F O,k K R B,k G F L,k B F J,k D O M,k D S T,k D Q K,k B F I,k G F K,k G E M,k E E S,k D L E,k F R R,k I D B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N F I K,N I L Q,N O Q R,N M O R,N E F J,N D F K,N B G I,N B G L],[k A A K,k A A O,k A A Q,k A A S,k K O F,k A L T,k B S G,k J K T,k B S I,k D O M,k D S T,k G R K,k G G G,k G E M,k A M J,k D K T,k D Q M,k I T B,k J A E,k E K S]), ([N J O Q,N B E L,N O Q R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k D G E,k D K R,k D S I,k E B E,k E G B,k E J G,k E L D,k K O F,k K R A,k B L S,k B Q D,k B Q R,k J K D,k J K T,k A A R,k A D M,k A O K,k B A J,k B G B,k A R J,k D J D,k B L R,k A I A,k B G F,k B Q F,k D T S,k F F I,k G F J,k G A S,k G F Q,k F E D,k A R I,k A F S,k A G A,k A G S,k B F O,k J O L,k G F T,k B B T,k I B E,k A K B,k I B G,k A G E,k G F L,k B O J,k K R D,k B S G,k K R E,k B S I,k I B F,k D I Q,k D K S,k A F L,k A F Q,k E O I,k E O J,k E L O,k J B L,k D B J,k B G S,k G Q K,k G G R,k E K S,k D O G,k J O R,k I G R,k E L E,k J D A]),
  ([P F I K,N M O R,P I J M,N O Q S,N B E L,N D I J,P E J O,P J O Q,P E F G,N B E K,N F I J,N E G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k B L S,k B L R,k I B F,k D I Q,k D K S,k A F M,k A F Q,k E L O,k F B J,k F B K,k F B L,k I G K,k I G Q,k D B I,k J A G,k J B M,k G F O,k J O L,k D S A,k B O J,k J D A,k J B K,k E L M,k J Q G,k J J D,k E K T]), ([N M O R,N B E L,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k K O F,k K R A,k K R F,k B L S,k G G A,k E L F,k J I M,k B S G,k J K T,k A A R,k A R J,k D J D,k D L J,k D T M,k D T O,k D T T,k B L R,k J I O,k J O J,k B S I,k D T S,k A E O,k G F D,k E A E,k A F S,k A G A,k J K M,k J K O,k F F B,k B I M,k B T L,k B M S,k B Q K,k G F T,k B B T,k F G I,k D S K,k A S J,k B O M,k G E T,k G F A,k A M M,k D M Q,k D O A,k D O T,k D Q B,k B A E,k I B G,k B F O,k A G F,k G F L,k K R G,k D O L,k D S S,k I T D,k K R E,k G F K,k G E M,k A M K,k B O J,k D D I,k D K T,k D L D,k D Q M,k J O L,k J A M,k E T I,k I K I,k E L B,k E S D,k J B D,k J G T,k D E S,k I E O]),
  ([N F I L,P M O R,P F J O,P J O Q],[k A A E,k A A O,k A A Q,k A A S,k J A D,k J O I,k B O J,k B O G,k J Q Q,k E E S]), ([N B E L,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K O F,k K R A,k K R F,k K R I,k B L S,k G G A,k J O I,k J K T,k A A R,k A R J,k D J D,k D T O,k D T Q,k D T T,k B L R,k J K I,k D T S,k A E O,k G F D,k G F J,k E A E,k A G A,k J K O,k J K Q,k F F B,k G F T,k B B T,k F G I,k D S K,k G E T,k G F A,k A M M,k D M Q,k D O A,k D Q I,k D Q J,k B A E,k K R J,k B G K,k A G F,k G F K,k D O M,k I B F,k D I Q,k D K S,k A F Q,k F B J,k F B K,k F B S,k I G Q,k J A G,k J B L,k J B Q,k A R D,k E L J,k D B T,k K R B]),
  ([N B G I,N F G S,P L M Q,P F I K,N F G Q,N K M O,P J O Q,P B D I,P D E F,N J O R,P G L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k B E G,k B E O,k B L S,k D D G,k D K K,k G E T,k F R F,k J A J,k B L R,k B D E,k D O A,k J O L,k D S K,k B O J,k E Q O,k F B L,k I J D,k G G B,k G G J,k G G D,k I G Q,k D R T,k D M E,k J D A,k J A I,k I B S,k E L K,k J B O]), ([P D E F,P F I K,P L M Q,N K M O,N E I J,P G I K,P J O Q,N J O R,P F J O,N D I J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k B R M,k B L S,k A D R,k A A R,k K R A,k B L R,k A E O,k F F A,k D T T,k A E M,k D S K,k E L O,k F B G,k F B J,k F B K,k D B I,k I T L,k J A G,k K R L,k J O L,k A G I,k A G Q,k E Q G,k F K J,k F S T,k D D O,k F D Q,k E A M,k F J G,k I S L,k E L K,k F K E]),
  ([P F I K,P J O Q,P I J O,P G K M,N E G K,P D E G,N F I J,N K M O,N E I J,P G I K,N D I J,N I M O,P B D F],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A S,k B M K,k B E M,k B L S,k J O I,k J K O,k B M J,k F G E,k B L R,k B O G,k D Q I,k F F T,k J I T,k D E A,k D O Q,k K R M,k A B M,k D K S,k F M G,k I B F,k J O L,k A J O,k E S A,k E S K,k E S M,k I E B,k I L E,k I L F,k J I Q,k D O R,k J G L,k J J T]), ([P B G I,P E J K,N D E F,P D E G,P L M Q,P B G L,N E G K,P F J O,P G I K,P I K M],[k A A O,k A A Q,k A G O,k F J O,k F J Q,k G I Q,k F K A,k J O O,k B S G,k I E M,k E R D,k F K E,k F K R,k D D I,k E A J,k G B D]),
  ([P F J O,P L Q S,P B D F,P D F I,P L M Q,P G I K,P I K M,P J O Q,N D E F,P D E G,N E G K,P E F K,P M O R],[k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k B I S,k F G F,k F L A,k K R J,k B G B,k A I L,k D T O,k G G G,k A Q Q,k J K O,k K R Q,k D O A,k D D G,k A B L,k E Q O,k I I I,k J E I,k F D I,k J O O,k E R D,k J G I,k G I J,k J A F]), ([N F J O,P L M Q,N K M R,P G I K,P I K M,P B D F,N J O R],[k A A A,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A S,k D Q I,k D T F,k E G E,k B M L,k G F A,k F J O,k G F T,k G I Q,k J O O,k F K S,k F I R,k F K T,k K J L,k J Q G,k J K F]),
  ([P J O Q,P M O R,P G I K,P D E G,N E G K,P B D F,P I J O,P G K M,N F I J,N E I J,N D I J],[k A A E,k A A K,k A A O,k A A Q,k A A S,k D A F,k F R O,k F R K,k J O I,k J K O,k J L B,k D A E,k B O G,k K R O,k J I T,k B F J,k D O M,k D S T,k E E O,k B F I,k F R J,k K R S,k I T T,k K R J,k F B O,k F G A,k D L E,k B M O,k K R R,k J O L]), ([P E G L,N B L M,P Q R T,P G I M,N D E F,N O Q R,P G K M,P A B G,P L M Q,P M Q S,P I K M],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K L K,k K O F,k K R A,k B K S,k J K T,k A A R,k D L J,k I B A,k D T S,k F F J,k F D I,k F D J,k G I E,k B B T,k J G F,k J G I,k J G O,k D K S,k B E E,k I D O,k B E D,k D O M,k D L E,k G I J,k E F E,k F B B,k J G R,k G D Q,k I I M,k G J E,k D Q O,k I I O,k D L I,k J B F,k J B I,k J I B,k G I K,k J Q F,k D Q L]),
  ([P B G L,N D E F,N O Q R,P L M Q,P M O R,P I K M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K L K,k K O F,k K R A,k B M L,k D A F,k B S T,k J K D,k J K T,k J L B,k A A R,k A R J,k D J D,k D L J,k D T O,k D T T,k I B A,k D A E,k B S S,k D T S,k E A B,k A E O,k A R I,k E A E,k A F K,k J K O,k B I M,k B B T,k J K S,k B S D,k B I Q,k F G I,k A G K,k F D F,k K R S,k B R R,k A M M,k F J K,k K R T,k D L F,k B Q R,k E B E,k E L D,k B Q F,k B A J,k J O L,k K R Q,k D D G,k A B L,k E Q L,k E Q O,k J E I,k J O O,k E R D,k K S A,k A Q F,k E A J,k I D E,k F B A,k E K L,k G D Q,k J Q T,k E Q R,k J A T,k J G O,k D L I,k G J E,k I I F,k D Q O]), ([N D E F,P F I L,N O Q R,P L M Q,P M O R,P I K M],[k A A D,k A A E,k A A O,k A A Q,k A A S,k K L K,k K O F,k K R A,k K R K,k K S B,k B M L,k J K T,k I B A,k A F T,k G G G,k B B T,k D O M,k D K S,k I B F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P F I L,P I K M,P M O R,P L M Q,N O Q R],[k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O B,k K R A,k K S D,k J K T,k A A R,k D T T,k F B O,k F F B,k D S T,k D S K,k F B G,k F B J,k F B K,k I S L,k J A I,k F R R,k J O O,k F K E,k J B O,k G G B,k D T K]), ([P I K M,P L M Q,N O Q R,P M O R],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K R K,k K S E,k D A F,k F S G,k B S T,k J O I,k J K T,k D T O,k B F L,k D T A,k D A E,k J B B,k B O G,k D T S,k J K O,k B F K,k J K S,k E E S,k K R S,k F K R,k F R R,k B G E,k G I Q,k B F O,k G E M,k D L E,k K S B,k A F T,k G G I,k I D B,k D Q K]),
  ([P E F I,N D F I,P Q R T,P F I M,P L M Q,P D E G,N I K M,P G K M,N E G K,P L Q S,P A D E,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k I B D,k B L S,k A E A,k A L S,k D O K,k B L R,k A D T,k J K O,k F I J,k I B F,k D Q I,k A G A,k A J O,k E S A,k E S B,k G B D,k E S M,k J G O,k I L E,k I E L,k I E M,k D O R,k D B L,k J J K,k J J T,k J I F,k E R D,k J G L,k G I E,k E J T,k J G R,k J Q T,k I I L,k E O T,k D O S,k I O R,k J L K]), ([P L M Q,P M O R,N O Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K O B,k K R A,k K S F,k B L S,k J I M,k B S T,k J K D,k J L B,k A A R,k A R J,k D L J,k D T O,k D T T,k D T R,k B L R,k J O J,k B S S,k J O S,k A E O,k A R I,k E A E,k F F B,k B I M,k B T L,k B S D,k D R T,k E A M,k E E O,k F F F,k F G I,k D S K,k F D F,k B R R,k F D Q,k B F E,k F F T,k B B T,k A M M,k E A G,k D D O,k B F D,k D O Q,k K R O,k B Q R,k E L D,k B Q F,k J O L,k K S G,k D K S,k E L O,k E R J,k E R M,k F S T,k D B I,k D T I,k G G J,k A B L,k E Q L,k E Q O,k E Q Q,k E R F,k E E B,k I T M,k A I B,k F B A,k E J T,k G I D,k G D Q,k J A L,k J Q T,k E Q R,k J A R,k J G O,k J J K,k G J F,k D M K,k D S B,k I G T]),
  ([P D E F,P D I K,N L M Q,N D I J,P A D E,P E F G],[k A A E,k A A K,k A A O,k A A Q,k E R J,k F S T,k E J Q,k E L O,k J O I,k E E D,k D B I,k E Q M,k G G J]), ([N I K M,P Q R T,P G K M,N L M Q,N E G K,P K O Q,P D E G,P A E G,N F I J,N D I J,P E F G,N I M O,N E I J,P B D F,N K M O],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k J S G,k B I R,k D R T,k E A M,k E E O,k E J R,k B R Q,k E J Q,k J O I,k J Q L,k F D B,k B E M,k B T F,k B R O,k F D Q,k F F T,k K R K,k D T O,k F G E,k D D O,k D O Q,k J I Q,k K S J,k D Q G,k D K S,k F I J,k I B F,k A J O,k E S B,k E S L,k I F S,k I F T,k I K A,k D O R,k D B L,k D O S,k J J K,k J L J,k J I F,k E O T,k J L K,k I O R]),
  ([N G L M,N D E F,N L M Q,N O Q R,P G I M,P Q R T,P I K M,P F J O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K L K,k D R Q,k E A K,k E E D,k K O F,k K R A,k E J I,k E K E,k E K O,k J O I,k J K T,k A A R,k D L J,k I B A,k B T E,k J E F,k D T S,k F F M,k F F O,k A J M,k F D F,k B B T,k J E E,k J G F,k F E L,k I E M,k D K S,k D D I,k I E B,k G B D,k D O M,k E E R,k J G Q,k J Q F,k E R E,k J I B,k G I J,k G J M,k J B F,k D Q O,k D L I,k I I A]), ([N D E F,P Q R T,N J K Q,P I K M,N L M Q,N O Q R,P G I M,P F J O],[k A A D,k A A E,k A A I,k A A O,k A A Q,k A A S,k K L K,k K O F,k K R A,k K S L,k B M L,k E L I,k E K E,k J O I,k J K T,k D E T,k I B A,k B T E,k B O G,k D T S,k E T L,k B B T,k E E S,k D K S,k I B F,k D O M,k G G G,k E Q M,k F K F,k D D G,k D A K,k F J R,k E K R,k J Q F,k F J S,k E E R]),
  ([P B G L,P F I K,N E I J,P M Q R,P Q R T,N K M S,P D E F,P E F G,P G L M],[k A A E,k A A G,k A A K,k A A O,k A A Q,k A G R,k F K D,k F B I,k J O I,k F K K,k E J Q,k E Q M,k F K F,k I T Q,k F S T,k J Q F,k D D O,k E A Q,k F D Q]), ([P M O R,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k D A B,k K O B,k K R A,k K S I,k E K O,k J O I,k J K T,k J L B,k A A R,k A R J,k D E T,k D L J,k D T O,k D T T,k B T F,k E J I,k E J Q,k E L G,k J O G,k B O G,k E A B,k A E O,k A R I,k E A E,k F F B,k F D F,k E A R,k E E S,k J I S,k J I T,k F F F,k F G I,k D S K,k E A G,k E G B,k E L D,k B B T,k A M M,k K S K,k K S M,k E L O,k F B G,k F B K,k F B L,k F B O,k D B I,k E E B,k J B R,k D S T,k J B J,k K S O,k G G B,k G G D,k G G J,k D T K,k D D O,k D M E,k B I A,k J B T,k B G T,k J Q F,k E R O,k D S A,k I G S]),
  ([N Q S T,N K Q S,N I L Q,P I J M,N M O R],[k A A O,k A A Q,k B S T,k J Q G,k B S R,k E K T,k E L M,k J J D]), ([N K Q R,N B G L,N A B D,N O Q R,N E F L,P E M O,P L Q S,N F G T,P F I K,N F G S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K R A,k K R K,k K S Q,k B L S,k B T M,k J I M,k J B L,k J O I,k B O J,k D T M,k D T T,k A E J,k B S G,k B L R,k B O M,k B G Q,k J K I,k A G Q,k A F D,k J J I,k A R F,k G E T,k G L T,k A R D,k D M M,k D M Q,k D B I,k B A E,k G G J,k G G E,k D S A,k J B K,k K S R,k J D A,k I G O,k I G R,k D S E,k E K S,k G G K,k G Q F,k D B J]),
  ([P G L O,P D E F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K O F,k K R A,k K S Q,k B L S,k B J G,k J I M,k B S T,k J O I,k J K D,k J K T,k A A R,k D T O,k B S G,k B L R,k B K T,k B S S,k J K I,k B J B,k A E O,k F F D,k F F K,k J K O,k B S I,k F K A,k J G T,k B S D,k F G G,k D S K,k I S K,k B M S,k B Q K,k A G O,k G F G,k F F S,k B R R,k G K R,k E L O,k F B K,k F B L,k G E M,k G E T,k D T G,k F A Q,k F K G,k D T B,k J B L,k D S S,k D M Q,k D O A,k G G B,k G G I,k J A J,k A R E,k G G M,k B A E,k G Q L,k J O L,k A R D,k D D E,k G G E,k G D D,k A K S,k D O G,k K S S,k J B M,k I G K,k I G M,k D S I,k E K S,k G J B,k G Q F,k D B J]), ([N B G L,P F I K,N O Q R,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K S Q,k K S T,k B E O,k B L S,k G G B,k J O I,k A A R,k A D Q,k D T O,k D T T,k E L F,k B F Q,k B L R,k J K I,k G G F,k G J I,k J K O,k A G Q,k B L K,k B F O,k D S O,k G E T,k G I B,k A Q T,k E L O,k F B J,k F B K,k F B L,k D M Q,k D O A,k D O G,k J A G,k J B L,k B A E,k J O L,k A R D,k G G E,k K S S,k J B M,k I G K,k I G M,k D S I,k E K S,k G J G,k G Q F,k D B J]),
  ([P K Q R,P B G L,N E F I,P D E F,N O Q R,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k K R A,k K S Q,k K S T,k B L S,k B T B,k D O O,k E K O,k J K D,k J K T,k A A R,k D T M,k D T O,k B S G,k B L R,k B T A,k B E Q,k D T S,k A L J,k J K O,k B S I,k B F D,k B S D,k F B Q,k D S K,k F B R,k B R S,k D T F,k E L O,k F B G,k F B K,k F K I,k I T A,k J B L,k J B M,k I T L,k A R B,k I G L,k D S I,k E B E,k E L D,k D T L,k B A I,k J Q D,k I T O,k F E D,k E K G,k E K S,k I S S,k I E J,k I S T,k A M A,k D D Q,k D M T,k A M E,k F S T,k J J G,k D B J,k E Q G,k E Q R,k I T J,k G J D,k D O R,k J G J]), ([P J M R,P F I K,N F G L,P B G L,N K Q R,P I J M,N I L Q],[k A A G,k J J E,k J J F,k I T I,k F K I])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F I K,P D E F,N O Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K S Q,k K S T,k K T A,k B E O,k B L S,k F B M,k F R F,k A A R,k A R J,k D T M,k D T T,k B S G,k B F Q,k F G E,k B L R,k D T S,k A R I,k F F B,k B S I,k B F O,k F F T,k D S K,k F B R,k K T B,k F B G,k F B J,k I T A,k J A G,k A R B,k J O L,k D T L,k B O J,k K T D,k D Q E,k I S T,k E K S,k E K T,k I T O,k E Q O,k F K J,k D D G,k F S T,k J Q G,k D D O,k F J S,k F D Q,k E A Q]), ([P D E F,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K S Q,k K T E,k B L S,k J O I,k J K T,k A A R,k D T O,k D T T,k B S G,k E E M,k J K I,k B F J,k D O M,k D S T,k D T S,k A E O,k J K O,k B S I,k B F I,k E F F,k A I I,k A Q A,k F B O,k G E M,k F G G,k F D Q,k F E A,k F B G,k A G Q,k E Q G,k F J L,k G K R,k I F G,k A T G,k F S T,k J O L,k D T E,k D T F,k B O J,k B F O,k E F A,k J A D,k F B R,k F K I,k E B E,k A R A,k B A I,k D T L,k F E D,k I T O,k D D Q,k E K S,k I E J]),
  ([P B G I,N I L Q,P B G L,P F M O,P E F J,N O Q R,P I K Q],[k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k K R A,k K S Q,k K T F,k B M M,k B M O,k J K T,k D L J,k D T M,k D T O,k D T T,k J O L,k D T S,k J K O,k B I M,k A G O,k F J S,k G K L,k F D F,k F K A,k K S R,k I E M,k I E O,k E R I,k F K J,k E G B,k D D J,k G B L,k G B D,k G A G,k I I I,k D O A]), ([N D F J,P E F J,N E G K,P D E G,N J O R],[k A A B,k A A K,k A A L,k A A O,k A A Q,k D Q I,k D Q A,k I E M,k I B G,k J G O,k F D I]),
  ([P J M O,P B G L,N F I K,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K T F,k E E M,k B S T,k J K D,k J K T,k A R J,k D L J,k D T M,k D T O,k D T T,k B S S,k B F J,k D T S,k I T B,k J K O,k B I M,k B S D,k B F I,k D K T,k E A F,k F D F,k K T I,k F G E,k G F A,k B G A,k A G O,k E Q G,k F J L,k E G B,k F K A,k J O L,k B O J,k J J D,k E G L,k I E O,k K T G,k D D J,k E E R,k B R S,k F K B,k I I D,k D O A,k F T L,k G A G,k G K M,k G B L,k E R G]), ([N I K Q,P M O Q,P G M O,P E K L,P A D E,N M O R,N E G K,P G I K,P B D F,P B G L,P B E L,P F J O,N F I K],[k A A B,k A A E,k A A G,k A A K,k A A Q,k D A A,k E E R,k I T T,k J A A,k E E M,k A E J,k B S G,k J M J,k D Q M,k B S I,k J A Q,k B R S,k B F F,k F I G,k F K I,k E F D,k I A K,k J E L,k J E J,k G I A,k G G T,k F K B,k E Q G,k I I E,k D O G,k A K S,k G D F,k G B F,k G K O,k E R G]),
  ([P B G I,P M O Q,N M O R,P A D E,P D E G,P G I K,P B G L,P O R T,P I K Q,P I M O],[k A A A,k A A B,k A A O,k A A Q,k F J S,k G K L,k F J T,k B L S,k J Q G,k B L R,k F J L,k J O L,k E R I,k F K J,k G B D,k G B L,k I I K,k G D K,k D O G]), ([P L Q S,P G I Q,P Q S T,P M R S,P B D F,N D E F,P M O Q,N E G K,N G K O,N M O R,N B G I,P D F I,P I M O,P B G L],[k A A D,k A A K,k A A O,k A A S,k D L Q,k F K J,k D D G,k D K J,k G F A,k J E J,k A B L,k J K O,k G G S,k G G T,k E R I,k K T I,k D O G,k D Q M,k G K B,k D D I,k I I K,k I E O,k E S B,k D L G,k J I D,k J B G]),
  ([P B G L,N F I K,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k J R R,k K O F,k K R A,k K R K,k K S Q,k K T F,k K T J,k B L S,k E E M,k J O I,k J K D,k J K T,k A A R,k D L J,k D T O,k D T T,k B S G,k B R J,k E B D,k E K S,k E K T,k K M T,k J K I,k B F J,k D O M,k D T S,k J K O,k B I M,k B S I,k E L B,k J Q B,k B F Q,k F G E,k B A K,k B F I,k B D B,k F D F,k B M S,k I T D,k B F O,k D Q I,k B A E,k D L E,k K T I,k B F G,k B D S,k D D I,k E F D,k E E E,k K T K,k B J E,k K T L,k B J D,k D D G,k E Q R,k J G G,k J G M,k J G O,k J Q G,k K T M,k J O K,k B L A,k E Q J,k E T I,k F F L,k G I A,k J A S,k D Q M,k D E S,k I E O]), ([N F I K,N O Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k J R R,k K O F,k K R A,k K R K,k K S Q,k K T F,k K T O,k B L S,k E E M,k J I M,k B S T,k J O I,k J K D,k J K T,k D L J,k D T O,k D T T,k B S G,k A F T,k J O J,k B S S,k J K I,k B F J,k D K E,k D O M,k J K O,k A G Q,k B I M,k B S I,k B T L,k B S D,k B F I,k A E Q,k G G G,k D D G,k G F A,k A S J,k B Q K,k B O M,k B R R,k D L E,k G G J,k D Q B,k K T I,k G R K,k B F O,k D K T,k G G I,k G G L,k I T B,k J A M,k A M J,k K R E,k D K Q,k E K T,k E L B,k D Q M,k B O J,k A G T,k J B D,k J O K,k J Q R,k D J A,k G J T,k I E O,k E Q S,k J G T]),
  ([N O Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k K O F,k K R A,k K R K,k K S Q,k K T F,k K T Q,k B L S,k A A R,k A R J,k D L J,k D T M,k D T O,k D T T,k B S G,k K L K,k B E O,k B L R,k A R I,k J K O,k F F B,k B S I,k I B A,k F G E,k B I M,k F F T,k B B T,k F D F,k F F J,k A I J,k D K S,k K T I,k D D O,k F I J,k F M G,k I B F,k D K T,k D B L,k J O L,k E S A,k E S B,k E O S,k J G O,k I L D,k B L E,k I E L,k I S Q,k K Q I,k I B T,k D O R,k E K S,k E K T,k E O T,k A M A,k J J Q,k D Q M,k I T E,k I T G,k J G K,k J I G,k D O S,k J L O,k I O S]), ([N E G K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k K T R,k B L S,k J K D,k J K T,k A A R,k B L R,k J O T,k E A I,k E A O,k E B B,k E E Q,k E I E,k E J A,k J G O,k A R K,k F D Q,k A S F,k B F E,k F L D,k F L G,k D L J,k A R I,k B F D,k D S K,k B B T,k F D I,k D D O,k I B F,k D K S,k E R K,k E R M,k J B L,k D T J]),
  ([N D F J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k K T R,k K T S,k B L S,k J O I,k J K D,k A A R,k F O O,k J K I,k J O T,k A L L,k E D T,k D R I,k B K B,k F F J,k G L J,k D A S,k K K J,k E M K,k D O E,k I R K]), ([P E L S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k K T R,k K T S,k K T T,k B L S,k J K D,k J K T,k A A R,k B S Q,k F O O,k B L R,k J O T,k E D T,k E F L,k E I E,k G L L,k F L D,k E M K,k F E R,k D F G,k E B Q,k J Q D,k G A M,k J K Q,k F I A,k E G F,k G T O]),
  ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k J R R,k J S G,k K T R,k K T S,k K T T,k L A A,k B L S,k J O I,k J K D,k J K T,k A A R,k J L E,k F O O,k I R K,k B L R,k B B K,k J O T,k D J R,k D O E,k E A O,k E B B,k E D T,k E E Q,k E I E,k E J A,k A E F,k A T B,k F E D,k B I O,k F L D,k F L G,k F I A,k A T A,k A I M,k B I M,k D S K,k E B M,k E B Q,k E B R,k E D F,k B B T,k G T O,k E M F,k F D F,k I E A,k J I R,k J K Q,k A Q K,k D L J,k B G O,k E D Q,k E G F,k I O Q,k I G A,k I J T,k I Q B,k E G G,k G T Q,k F S L,k E D I,k D B E,k E J J,k J L L,k F G G,k J Q J,k J J R,k I G D,k D R D,k G M M,k J K B,k E F T])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13)))) (.node (.node (.leaf rs14) (.leaf rs15)) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))))

set_option maxRecDepth 8192 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [N I L S,N D F G] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 9 14 <;> first | rfl | exact absurd ⟨N I L S, by simp, hv⟩ hne), (by cases hv : fn 2 4 5 <;> first | rfl | exact absurd ⟨N D F G, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [P I L S] := ⟨P I L S, List.Mem.head _, p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
    · exact he13
    · exact he14
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2.main
