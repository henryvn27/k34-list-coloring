import Lean
import FlexK34PaletteBridge
import FlexK34OddLeft
import FlexK34FiveOneFourDistinct
import FlexK34FiveTwoThreeDistinct
import FlexK34FiveThreeTwo
import FlexK34Seven211
import FlexK34Seven1111Inside

/-! Private unchecked dispatcher candidate; never elaborated or executed. -/
namespace FlexK34.Dispatch

open FlexK34 FlexK34.OddSmall
universe u

private def swapZero {k : Nat} (a x : Fin (k + 1)) : Fin (k + 1) :=
  if x = a then 0 else if x = 0 then a else x

private theorem swapZeroInvolutive {k : Nat} (a x : Fin (k + 1)) :
    swapZero a (swapZero a x) = x := by
  by_cases h : x = a
  · subst x
    by_cases ha : a = 0
    · subst a
      simp [swapZero]
    · have h0a : (0 : Fin (k + 1)) ≠ a := fun he => ha he.symm
      simp [swapZero, h0a]
  · by_cases hz : x = 0
    · subst x
      simp [swapZero, h]
    · simp [swapZero, h, hz]

private theorem swapZeroInjective {k : Nat} (a : Fin (k + 1))
    {x y : Fin (k + 1)} (h : swapZero a x = swapZero a y) : x = y :=
  (swapZeroInvolutive a x).symm.trans
    ((congrArg (swapZero a) h).trans (swapZeroInvolutive a y))

private theorem succNeZero {k : Nat} (i : Fin k) : i.succ ≠ 0 := by
  intro h
  have hv : Nat.succ i.val = 0 := by
    simpa using congrArg (fun z : Fin (k + 1) => z.val) h
  exact Nat.succ_ne_zero _ hv

-- The zero branch is impossible; the other branch removes the successor tag.
private def dropZero {k : Nat} (x : Fin (k + 1)) : x ≠ 0 → Fin k :=
  Fin.cases (motive := fun i => i ≠ 0 → Fin k)
    (fun h => (h rfl).elim) (fun j _ => j) x

private theorem dropZeroRecover {k : Nat} (x : Fin (k + 1)) (nz : x ≠ 0) :
    (dropZero x nz).succ = x := by
  revert nz
  refine Fin.cases ?_ (fun j => ?_) x
  · intro h
    exact (h rfl).elim
  · intro h
    simp [dropZero]

private theorem noSuccInto (k : Nat) :
    ¬ (∃ f : Fin (k + 1) → Fin k, ∀ i j, f i = f j → i = j) := by
  induction k with
  | zero =>
    intro h
    obtain ⟨f, _⟩ := h
    exact Fin.elim0 (f 0)
  | succ k ih =>
    intro h
    obtain ⟨f, hf⟩ := h
    let g : Fin (k + 2) → Fin (k + 1) :=
      fun i => swapZero (f 0) (f i)
    have g0 : g 0 = 0 := by
      change swapZero (f 0) (f 0) = 0
      simp [swapZero]
    have hg : ∀ i j, g i = g j → i = j := by
      intro i j he
      exact hf i j (swapZeroInjective (f 0) he)
    have nz (i : Fin (k + 1)) : g i.succ ≠ 0 := by
      intro he
      exact succNeZero i (hg i.succ 0 (he.trans g0.symm))
    let small : Fin (k + 1) → Fin k := fun i => dropZero (g i.succ) (nz i)
    apply ih
    refine ⟨small, ?_⟩
    intro i j he
    have sameValue : g i.succ = g j.succ := by
      calc
        g i.succ = (small i).succ := (dropZeroRecover (g i.succ) (nz i)).symm
        _ = (small j).succ := congrArg Fin.succ he
        _ = g j.succ := dropZeroRecover (g j.succ) (nz j)
    have sameIndex : i.succ = j.succ := hg _ _ sameValue
    have sameNat := congrArg (fun z : Fin (k + 2) => z.val) sameIndex
    change Nat.succ i.val = Nat.succ j.val at sameNat
    exact Fin.ext (Nat.succ.inj sameNat)

private theorem finBound {l m : Nat} (f : Fin l → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : l ≤ m := by
  apply Nat.le_of_not_gt
  intro bad
  have le : m + 1 ≤ l := bad
  let fit (i : Fin (m + 1)) : Fin l := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  apply noSuccInto m
  refine ⟨fun i => f (fit i), ?_⟩
  intro i j eq
  exact Fin.ext (congrArg (fun z : Fin l => z.val) (inj (fit i) (fit j) eq))

private theorem finOnto {m : Nat} (f : Fin (m + 1) → Fin (m + 1))
    (inj : ∀ i j, f i = f j → i = j) (x : Fin (m + 1)) : ∃ i, f i = x := by
  classical
  by_cases found : ∃ i, f i = x
  · exact found
  · have nz (i : Fin (m + 1)) : swapZero x (f i) ≠ 0 := by
      intro h
      have hzero : swapZero x x = 0 := by simp [swapZero]
      exact found ⟨i,swapZeroInjective x (h.trans hzero.symm)⟩
    let g (i : Fin (m + 1)) : Fin m := dropZero (swapZero x (f i)) (nz i)
    have lift (i : Fin (m + 1)) : (g i).succ = swapZero x (f i) :=
      dropZeroRecover (swapZero x (f i)) (nz i)
    exfalso
    refine noSuccInto m ⟨g, ?_⟩
    intro i j eq
    exact inj i j (swapZeroInjective x
      ((lift i).symm.trans ((congrArg Fin.succ eq).trans (lift j))))

private theorem leftEq {i j : Fin 3} : Vertex.left i = Vertex.left j ↔ i = j := by
  constructor
  · intro h; injection h
  · intro h; exact congrArg Vertex.left h

private theorem rightEq {i j : Fin 4} : Vertex.right i = Vertex.right j ↔ i = j := by
  constructor
  · intro h; injection h
  · intro h; exact congrArg Vertex.right h

private theorem notCross {i : Fin 3} {j : Fin 4} : Vertex.left i ≠ Vertex.right j := by
  intro h; cases h

private def lefts : List Vertex → List (Fin 3)
  | [] => []
  | .left i :: ds => i :: lefts ds
  | .right _ :: ds => lefts ds

private def rights : List Vertex → List (Fin 4)
  | [] => []
  | .left _ :: ds => rights ds
  | .right i :: ds => i :: rights ds

private theorem memLeft (i : Fin 3) (D : List Vertex) : i ∈ lefts D ↔ Vertex.left i ∈ D := by
  induction D with
  | nil => constructor <;> intro h <;> cases h
  | cons v D ih =>
    cases v with
    | left j => simp only [lefts,List.mem_cons,leftEq,ih]
    | right j => simp only [lefts,List.mem_cons,notCross,false_or,ih]

private theorem memRight (i : Fin 4) (D : List Vertex) : i ∈ rights D ↔ Vertex.right i ∈ D := by
  induction D with
  | nil => constructor <;> intro h <;> cases h
  | cons v D ih =>
    cases v with
    | left j =>
      have nc : Vertex.right i ≠ Vertex.left j := Ne.symm notCross
      simp only [rights,List.mem_cons,nc,false_or,ih]
    | right j => simp only [rights,List.mem_cons,rightEq,ih]

private theorem ndLeft (D : List Vertex) (hn : D.Nodup) : (lefts D).Nodup := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons v D ih =>
    obtain ⟨hd,nt⟩ := List.nodup_cons.mp hn
    cases v with
    | left i =>
      exact List.nodup_cons.mpr ⟨fun h => hd ((memLeft i D).mp h),ih nt⟩
    | right i => exact ih nt

private theorem ndRight (D : List Vertex) (hn : D.Nodup) : (rights D).Nodup := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons v D ih =>
    obtain ⟨hd,nt⟩ := List.nodup_cons.mp hn
    cases v with
    | left i => exact ih nt
    | right i =>
      exact List.nodup_cons.mpr ⟨fun h => hd ((memRight i D).mp h),ih nt⟩

private theorem count (D : List Vertex) : (lefts D).length + (rights D).length = D.length := by
  induction D with
  | nil => rfl
  | cons v D ih =>
    cases v <;> simp only [lefts,rights,List.length_cons] <;> omega

private def peek {α : Type} : (l : List α) → Fin l.length → α
  | [], i => Fin.elim0 i
  | a :: l, i => Fin.cases a (peek l) i

private theorem peekMem {α : Type} (l : List α) : ∀ i : Fin l.length, peek l i ∈ l := by
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a l ih =>
    intro i
    refine Fin.cases (List.mem_cons.mpr (Or.inl rfl)) (fun j => ?_) i
    exact List.mem_cons.mpr (Or.inr (ih j))

private theorem peekInj {α : Type} (l : List α) (hn : l.Nodup) :
    ∀ i j : Fin l.length, peek l i = peek l j → i = j := by
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hn
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j
      refine Fin.cases (fun _ => rfl) (fun t => ?_) j
      intro eq
      have h : a = peek l t := eq
      have ha : a ∈ l := by rw [h]; exact peekMem l t
      exact (out ha).elim
    · intro j
      refine Fin.cases ?_ (fun t => ?_) j
      · intro eq
        have h : peek l k = a := eq
        have ha : a ∈ l := by rw [← h]; exact peekMem l k
        exact (out ha).elim
      · intro eq
        exact congrArg Fin.succ (ih nd k t eq)

private def fitLength {α : Type} {l : List α} {k : Nat} (len : l.length = k)
    (i : Fin k) : Fin l.length :=
  ⟨i.val,by rw [len]; exact i.isLt⟩

private structure Slots (D : List Vertex) (k m : Nat) where
  l : Fin k → Fin 3
  r : Fin m → Fin 4
  li : ∀ i j, l i = l j → i = j
  ri : ∀ i j, r i = r j → i = j
  lm : ∀ i, Vertex.left (l i) ∈ D
  rm : ∀ i, Vertex.right (r i) ∈ D

private def slots (D : List Vertex) (hn : D.Nodup) {k m : Nat}
    (hL : (lefts D).length = k) (hR : (rights D).length = m) : Slots D k m where
  l := fun i => peek (lefts D) (fitLength hL i)
  r := fun i => peek (rights D) (fitLength hR i)
  li := fun i j e => Fin.ext (congrArg (fun z : Fin (lefts D).length => z.val) (peekInj _ (ndLeft D hn) _ _ e))
  ri := fun i j e => Fin.ext (congrArg (fun z : Fin (rights D).length => z.val) (peekInj _ (ndRight D hn) _ _ e))
  lm := fun i => (memLeft _ D).mp (peekMem _ (fitLength hL i))
  rm := fun i => (memRight _ D).mp (peekMem _ (fitLength hR i))

private theorem allLeft {D : List Vertex} {m : Nat} (S : Slots D 3 m) :
    ∀ i : Fin 3, Vertex.left i ∈ D := by
  intro i
  obtain ⟨j,h⟩ := finOnto S.l S.li i
  rw [← h]
  exact S.lm j

private theorem allRight {D : List Vertex} {k : Nat} (S : Slots D k 4) :
    ∀ i : Fin 4, Vertex.right i ∈ D := by
  intro i
  obtain ⟨j,h⟩ := finOnto S.r S.ri i
  rw [← h]
  exact S.rm j

private def rightValue {n : Nat} {D : List Vertex} {k m : Nat} (S : Slots D k m)
    (r : Request (Fin n) D) (j : Fin m) : Fin n :=
  r ⟨Vertex.right (S.r j),S.rm j⟩

private theorem all3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  exact Fin.cases c (fun z => Fin.elim0 z) k

private def tab3 {α : Type} (a b c : α) : Fin 3 → α :=
  (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0)))

private theorem tab3Inj {α : Type} {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ i j, tab3 a b c i = tab3 a b c j → i = j := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals
    intro e
    first
    | rfl
    | exact (ab e).elim
    | exact (ab e.symm).elim
    | exact (ac e).elim
    | exact (ac e.symm).elim
    | exact (bc e).elim
    | exact (bc e.symm).elim

private theorem all4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  refine Fin.cases c (fun l => ?_) k
  exact Fin.cases d (fun z => Fin.elim0 z) l

private def tab4 {α : Type} (a b c d : α) : Fin 4 → α :=
  (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))

private theorem tab4Inj {α : Type} {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ i j, tab4 a b c d i = tab4 a b c d j → i = j := by
  refine all4 ?_ ?_ ?_ ?_
  all_goals refine all4 ?_ ?_ ?_ ?_
  all_goals
    intro e
    first
    | rfl
    | exact (ab e).elim
    | exact (ab e.symm).elim
    | exact (ac e).elim
    | exact (ac e.symm).elim
    | exact (ad e).elim
    | exact (ad e.symm).elim
    | exact (bc e).elim
    | exact (bc e.symm).elim
    | exact (bd e).elim
    | exact (bd e.symm).elim
    | exact (cd e).elim
    | exact (cd e.symm).elim

private theorem other3 : ∀ p q : Fin 3, p ≠ q → ∃ r : Fin 3, p ≠ r ∧ q ≠ r := by
  refine all3 ?_ ?_ ?_
  · refine all3 ?_ ?_ ?_
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨2,by decide,by decide⟩
    · intro _; exact ⟨1,by decide,by decide⟩
  · refine all3 ?_ ?_ ?_
    · intro _; exact ⟨2,by decide,by decide⟩
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨0,by decide,by decide⟩
  · refine all3 ?_ ?_ ?_
    · intro _; exact ⟨1,by decide,by decide⟩
    · intro _; exact ⟨0,by decide,by decide⟩
    · intro h; exact (h rfl).elim

private theorem other4 : ∀ p q : Fin 4, p ≠ q → ∃ r s : Fin 4, p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  refine all4 ?_ ?_ ?_ ?_
  · refine all4 ?_ ?_ ?_ ?_
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨2,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨1,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨1,2,by decide,by decide,by decide,by decide,by decide⟩
  · refine all4 ?_ ?_ ?_ ?_
    · intro _; exact ⟨2,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨0,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨0,2,by decide,by decide,by decide,by decide,by decide⟩
  · refine all4 ?_ ?_ ?_ ?_
    · intro _; exact ⟨1,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨0,3,by decide,by decide,by decide,by decide,by decide⟩
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨0,1,by decide,by decide,by decide,by decide,by decide⟩
  · refine all4 ?_ ?_ ?_ ?_
    · intro _; exact ⟨1,2,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨0,2,by decide,by decide,by decide,by decide,by decide⟩
    · intro _; exact ⟨0,1,by decide,by decide,by decide,by decide,by decide⟩
    · intro h; exact (h rfl).elim

private structure Order (m : Nat) where
  f : Fin m → Fin m
  inj : ∀ i j, f i = f j → i = j

private def order3 (p q s : Fin 3) (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s) : Order 3 :=
  ⟨tab3 p q s,tab3Inj pq ps qs⟩

private def order4 (p q s t : Fin 4) (pq : p ≠ q) (ps : p ≠ s) (pt : p ≠ t)
    (qs : q ≠ s) (qt : q ≠ t) (st : s ≠ t) : Order 4 :=
  ⟨tab4 p q s t,tab4Inj pq ps pt qs qt st⟩

private def identity (m : Nat) : Order m := ⟨fun i => i,fun _ _ e => e⟩

private inductive Pattern3 {n : Nat} (b : Fin 3 → Fin n) : Prop where
  | triple : b 1 = b 0 → b 2 = b 0 → Pattern3 b
  | pairSingle : b 1 = b 0 → b 0 ≠ b 2 → Pattern3 b
  | different : (∀ i j, b i = b j → i = j) → Pattern3 b

private theorem classify3 {n : Nat} (b : Fin 3 → Fin n) :
    ∃ e : Order 3, Pattern3 (fun j => b (e.f j)) := by
  classical
  by_cases h : ∃ p q, p ≠ q ∧ b q = b p
  · obtain ⟨p,q,pq,same⟩ := h
    obtain ⟨s,ps,qs⟩ := other3 p q pq
    let e := order3 p q s pq ps qs
    by_cases ss : b s = b p
    · exact ⟨e,Pattern3.triple same ss⟩
    · exact ⟨e,Pattern3.pairSingle same (fun h => ss h.symm)⟩
  · refine ⟨identity 3,Pattern3.different ?_⟩
    intro i j same
    by_cases e : i = j
    · exact e
    · exact (h ⟨i,j,e,same.symm⟩).elim

private inductive Pattern4 {n : Nat} (b : Fin 4 → Fin n) : Prop where
  | four : b 1 = b 0 → b 2 = b 0 → b 3 = b 0 → Pattern4 b
  | tripleSingle : b 1 = b 0 → b 2 = b 0 → b 0 ≠ b 3 → Pattern4 b
  | twoPairs : b 1 = b 0 → b 3 = b 2 → b 0 ≠ b 2 → Pattern4 b
  | pairSingles : b 1 = b 0 → b 0 ≠ b 2 → b 0 ≠ b 3 → b 2 ≠ b 3 → Pattern4 b
  | different : (∀ i j, b i = b j → i = j) → Pattern4 b

private theorem classify4 {n : Nat} (b : Fin 4 → Fin n) :
    ∃ e : Order 4, Pattern4 (fun j => b (e.f j)) := by
  classical
  by_cases h : ∃ p q, p ≠ q ∧ b q = b p
  · obtain ⟨p,q,pq,same⟩ := h
    obtain ⟨s,t,ps,pt,qs,qt,st⟩ := other4 p q pq
    let e := order4 p q s t pq ps pt qs qt st
    by_cases ss : b s = b p
    · by_cases tt : b t = b p
      · exact ⟨e,Pattern4.four same ss tt⟩
      · exact ⟨e,Pattern4.tripleSingle same ss (fun h => tt h.symm)⟩
    · by_cases tt : b t = b p
      · let flip := order4 p q t s pq pt ps qt qs (Ne.symm st)
        exact ⟨flip,Pattern4.tripleSingle same tt (fun h => ss h.symm)⟩
      · by_cases ts : b t = b s
        · exact ⟨e,Pattern4.twoPairs same ts (fun h => ss h.symm)⟩
        · exact ⟨e,Pattern4.pairSingles same (fun h => ss h.symm)
            (fun h => tt h.symm) (fun h => ts h.symm)⟩
  · refine ⟨identity 4,Pattern4.different ?_⟩
    intro i j same
    by_cases eq : i = j
    · exact eq
    · exact (h ⟨i,j,eq,same.symm⟩).elim

private def reorder {D : List Vertex} {k m : Nat} (S : Slots D k m) (e : Order m) :
    Slots D k m where
  l := S.l
  r := fun i => S.r (e.f i)
  li := S.li
  ri := fun i j eq => e.inj i j (S.ri _ _ eq)
  lm := S.lm
  rm := fun i => S.rm (e.f i)

private theorem rightSlotNe {D : List Vertex} {k m : Nat} (S : Slots D k m)
    {i j : Fin m} (ne : i ≠ j) : S.r i ≠ S.r j := fun e => ne (S.ri i j e)

private theorem leftSlotNe {D : List Vertex} {k m : Nat} (S : Slots D k m)
    {i j : Fin k} (ne : i ≠ j) : S.l i ≠ S.l j := fun e => ne (S.li i j e)

private theorem injectRightColorsAll {n : Nat} {D : List Vertex} {k : Nat}
    (S : Slots D k 4) (r : Request (Fin n) D)
    (diff : ∀ i j, rightValue S r i = rightValue S r j → i = j)
    (i j : Fin 4)
    (eq : r ⟨Vertex.right i,allRight S i⟩ = r ⟨Vertex.right j,allRight S j⟩) :
    i = j := by
  obtain ⟨p,hp⟩ := finOnto S.r S.ri i
  obtain ⟨q,hq⟩ := finOnto S.r S.ri j
  have same : rightValue S r p = rightValue S r q := by
    cases hp
    cases hq
    exact eq
  exact hp.symm.trans ((congrArg S.r (diff p q same)).trans hq)

private theorem three03 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (len : D.length = 3)
    (S : Slots D 0 3) : Certificate L D r := by
  obtain ⟨e,raw⟩ := classify3 (rightValue S r)
  let T := reorder S e
  have pat : Pattern3 (rightValue T r) := raw
  have repeated (eq : rightValue T r 1 = rightValue T r 0) : Certificate L D r :=
    repeatedRightAtThree hL len (T.r 0) (T.r 1) (rightSlotNe T (i := 0) (j := 1) (by decide))
      (T.rm 0) (T.rm 1) eq.symm
  cases pat with
  | triple h1 _ => exact repeated h1
  | pairSingle h1 _ => exact repeated h1
  | different h =>
    exact FlexK34.OddDistinctRight.threeRightDistinct hL len (T.r 0) (T.r 1) (T.r 2)
      (rightSlotNe T (i := 0) (j := 1) (by decide)) (rightSlotNe T (i := 0) (j := 2) (by decide)) (rightSlotNe T (i := 1) (j := 2) (by decide))
      (T.rm 0) (T.rm 1) (T.rm 2)
      (fun e => (by decide : (0 : Fin 3) ≠ 1) (h 0 1 e))
      (fun e => (by decide : (0 : Fin 3) ≠ 2) (h 0 2 e))
      (fun e => (by decide : (1 : Fin 3) ≠ 2) (h 1 2 e))

private theorem three12 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 3) (S : Slots D 1 2) : Certificate L D r := by
  by_cases e : rightValue S r 0 = rightValue S r 1
  · exact repeatedRightAtThree hL len (S.r 0) (S.r 1) (rightSlotNe S (i := 0) (j := 1) (by decide))
      (S.rm 0) (S.rm 1) e
  · exact FlexK34.OddDistinctRight.oneLeftTwoRightDistinct hL hr len (S.l 0) (S.r 0) (S.r 1)
      (rightSlotNe S (i := 0) (j := 1) (by decide)) (S.lm 0) (S.rm 0) (S.rm 1) e

private theorem three21 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 3) (S : Slots D 2 1) : Certificate L D r :=
  FlexK34.OddLeft.twoLeftOneRight hL hr len (S.l 0) (S.l 1) (leftSlotNe S (i := 0) (j := 1) (by decide))
    (S.r 0) (S.lm 0) (S.lm 1) (S.rm 0)

private theorem three30 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 3) (S : Slots D 3 0) : Certificate L D r :=
  FlexK34.OddLeft.threeLeft hL hr len (allLeft S 0) (allLeft S 1) (allLeft S 2)

private theorem five14 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 5) (S : Slots D 1 4) : Certificate L D r := by
  obtain ⟨e,raw⟩ := classify4 (rightValue S r)
  let T := reorder S e
  have pat : Pattern4 (rightValue T r) := raw
  have majority (h1 : rightValue T r 1 = rightValue T r 0)
      (h2 : rightValue T r 2 = rightValue T r 0) : Certificate L D r :=
    FlexK34.FiveOneFour.atLeastThreeSame hL len (T.r 0) (T.r 1) (T.r 2)
      (rightSlotNe T (i := 0) (j := 1) (by decide)) (rightSlotNe T (i := 0) (j := 2) (by decide)) (rightSlotNe T (i := 1) (j := 2) (by decide))
      (T.rm 0) (T.rm 1) (T.rm 2) h1.symm h2.symm
  cases pat with
  | four h1 h2 _ => exact majority h1 h2
  | tripleSingle h1 h2 _ => exact majority h1 h2
  | twoPairs h1 h3 h =>
    exact FlexK34.FiveOneFour.doubles22 hL hr len (T.l 0) (T.r 0) (T.r 1) (T.r 2) (T.r 3)
      (rightSlotNe T (i := 0) (j := 1) (by decide)) (rightSlotNe T (i := 2) (j := 3) (by decide)) (rightSlotNe T (i := 0) (j := 2) (by decide))
      (rightSlotNe T (i := 1) (j := 2) (by decide)) (T.lm 0) (T.rm 0) (T.rm 1) (T.rm 2) (T.rm 3)
      h1.symm h3.symm h
  | pairSingles h1 h2 h3 h23 =>
    exact FlexK34.FiveOneFour.doubleAndSingles211 hL len (T.r 0) (T.r 1) (T.r 2) (T.r 3)
      (rightSlotNe T (i := 0) (j := 1) (by decide)) (rightSlotNe T (i := 0) (j := 2) (by decide)) (rightSlotNe T (i := 1) (j := 2) (by decide))
      (rightSlotNe T (i := 0) (j := 3) (by decide)) (rightSlotNe T (i := 1) (j := 3) (by decide))
      (T.rm 0) (T.rm 1) (T.rm 2) (T.rm 3) h1.symm h2 h3 h23
  | different h =>
    exact FlexK34.FiveOneFourDistinct.fourDistinctRight1111 hL hr len (T.l 0) (T.lm 0)
      (allRight T) (injectRightColorsAll T r h)

private theorem five23 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 5) (S : Slots D 2 3) : Certificate L D r := by
  obtain ⟨e,raw⟩ := classify3 (rightValue S r)
  let T := reorder S e
  have pat : Pattern3 (rightValue T r) := raw
  let I : FlexK34.FiveTwoThree.Instance L D r :=
    ⟨hL,hr,len,T.l 0,T.l 1,T.r 0,T.r 1,T.r 2,
      leftSlotNe T (i := 0) (j := 1) (by decide),rightSlotNe T (i := 0) (j := 1) (by decide),rightSlotNe T (i := 0) (j := 2) (by decide),
      rightSlotNe T (i := 1) (j := 2) (by decide),T.lm 0,T.lm 1,T.rm 0,T.rm 1,T.rm 2⟩
  cases pat with
  | triple h1 h2 => exact FlexK34.FiveTwoThree.threeEqualRight I h1.symm h2.symm
  | pairSingle h1 h => exact FlexK34.FiveTwoThree.doubleAndSingle I h1.symm h
  | different h =>
    have align : ∀ p, FlexK34.FiveTwoThreeDistinct.rightColor I p = rightValue T r p :=
      all3 (P := fun p => FlexK34.FiveTwoThreeDistinct.rightColor I p = rightValue T r p)
        rfl rfl rfl
    exact FlexK34.FiveTwoThreeDistinct.distinctRight111 I
      (fun p q eq => h p q ((align p).symm.trans (eq.trans (align q))))

private theorem five32 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 5) (S : Slots D 3 2) : Certificate L D r :=
  FlexK34.FiveThreeTwo.threeLeftTwoRight
    (⟨hL,hr,len,allLeft S,S.r 0,S.r 1,rightSlotNe S (i := 0) (j := 1) (by decide),S.rm 0,S.rm 1⟩ :
      FlexK34.FiveThreeTwo.Instance L D r)

private theorem seven34 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (len : D.length = 7) (S : Slots D 3 4) : Certificate L D r := by
  classical
  obtain ⟨e,raw⟩ := classify4 (rightValue S r)
  let T := reorder S e
  let I : FlexK34.Seven.Instance L D r := ⟨hL,hr,len,allLeft T,T.r,T.ri,T.rm⟩
  have pat : Pattern4 I.b := raw
  cases pat with
  | four h1 h2 h3 =>
    exact FlexK34.Seven.fourEqual I (all4 (P := fun j => I.b j = I.b 0) rfl h1 h2 h3)
  | tripleSingle h1 h2 h => exact FlexK34.Seven.tripleAndSingle I h1 h2 h
  | twoPairs h1 h3 h => exact FlexK34.Seven.twoDoubles I h1 h3 h
  | pairSingles h1 h2 h3 h23 => exact FlexK34.Seven211.pattern211 I h1 h2 h3 h23
  | different h =>
    by_cases outside : ∃ i : Fin 3, ∀ j : Fin 4, I.a i ≠ I.b j
    · obtain ⟨i,out⟩ := outside
      exact FlexK34.Seven.distinctRightOutside I h i out
    · have inside (i : Fin 3) : ∃ j : Fin 4, I.b j = I.a i := by
        by_cases found : ∃ j : Fin 4, I.b j = I.a i
        · exact found
        · exact (outside ⟨i,fun j eq => found ⟨j,eq.symm⟩⟩).elim
      exact FlexK34.Seven1111Inside.distinctRightAllInside I h inside

/-- Dispatch on the two side counts for any nodup odd request domain. The
    only reordered objects are the slot names used to call the case lemmas. -/
theorem oddCertificate {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (hL : ThreeElementLists L) (hr : ValidRequest L D r)
    (nd : D.Nodup) (odd : ∃ q : Nat, D.length = 2 * q + 1) : Certificate L D r := by
  obtain ⟨q,oddLength⟩ := odd
  have sum := count D
  have leftBound : (lefts D).length ≤ 3 := finBound (peek (lefts D)) (peekInj _ (ndLeft D nd))
  have rightBound : (rights D).length ≤ 4 := finBound (peek (rights D)) (peekInj _ (ndRight D nd))
  have leftCases : (lefts D).length = 0 ∨ (lefts D).length = 1 ∨
      (lefts D).length = 2 ∨ (lefts D).length = 3 := by omega
  rcases leftCases with h0 | h1 | h2 | h3
  · have rightCases : (rights D).length = 1 ∨ (rights D).length = 3 := by omega
    rcases rightCases with h1 | h3
    · let S := slots D nd h0 h1
      exact oneRight hL (by omega) (S.r 0) (S.rm 0)
    · exact three03 hL (by omega) (slots D nd h0 h3)
  · have rightCases : (rights D).length = 0 ∨ (rights D).length = 2 ∨
        (rights D).length = 4 := by omega
    rcases rightCases with h0 | h2 | h4
    · let S := slots D nd h1 h0
      exact oneLeft hL hr (by omega) (S.l 0) (S.lm 0)
    · exact three12 hL hr (by omega) (slots D nd h1 h2)
    · exact five14 hL hr (by omega) (slots D nd h1 h4)
  · have rightCases : (rights D).length = 1 ∨ (rights D).length = 3 := by omega
    rcases rightCases with h1 | h3
    · exact three21 hL hr (by omega) (slots D nd h2 h1)
    · exact five23 hL hr (by omega) (slots D nd h2 h3)
  · have rightCases : (rights D).length = 0 ∨ (rights D).length = 2 ∨
        (rights D).length = 4 := by omega
    rcases rightCases with h0 | h2 | h4
    · exact three30 hL hr (by omega) (slots D nd h3 h0)
    · exact five32 hL hr (by omega) (slots D nd h3 h2)
    · exact seven34 hL hr (by omega) (slots D nd h3 h4)

theorem oddFiniteLower : FlexK34.LowerDependencies.OddFiniteLower := by
  intro n L hL D nd nonempty odd r hr
  exact solveCertificate hL hr (oddCertificate hL hr nd odd)

theorem finiteLower : FlexK34.Candidate.FiniteLower :=
  FlexK34.LowerDependencies.finiteLowerOfOdd oddFiniteLower

/-- Exact frozen statement, candidate only. Its classical dependencies and
    elaboration have not been evaluated in an isolated checker. -/
theorem exactHalf : FlexK34.ExactHalf.{u} :=
  FlexK34.PaletteBridge.exactOfFiniteLower finiteLower

end FlexK34.Dispatch
