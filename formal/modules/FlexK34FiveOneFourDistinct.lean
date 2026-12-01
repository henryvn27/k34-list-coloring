import FlexK34OddSmall

/-! Private unchecked source for total five, (1,4), right pattern 1111. -/
namespace FlexK34.FiveOneFourDistinct

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall
open FlexK34.LowerDependencies

private theorem all3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  exact Fin.cases c (fun z => Fin.elim0 z) k

private theorem all5 {P : Fin 5 → Prop} (a : P 0) (b : P 1) (c : P 2)
    (d : P 3) (e : P 4) : ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  refine Fin.cases c (fun l => ?_) k
  refine Fin.cases d (fun m => ?_) l
  exact Fin.cases e (fun z => Fin.elim0 z) m

private theorem thirdRows : ∀ t : Fin 3, ∃ j k, t ≠ j ∧ t ≠ k ∧ j ≠ k := by
  refine all3 ?_ ?_ ?_
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private theorem coverRows : ∀ t j k i : Fin 3,
    t ≠ j → t ≠ k → j ≠ k → i = t ∨ i = j ∨ i = k := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals decide

private theorem shortAt {n : Nat} (x : Choice n) :
    ∀ i j : Fin 3, i ≠ j → x i = x j → Short x := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals
    intro ne he
    first
    | exact (ne rfl).elim
    | exact Or.inl he
    | exact Or.inl he.symm
    | exact Or.inr (Or.inl he)
    | exact Or.inr (Or.inl he.symm)
    | exact Or.inr (Or.inr he)
    | exact Or.inr (Or.inr he.symm)

private structure Rows where
  t : Fin 3
  j : Fin 3
  k : Fin 3
  tj : t ≠ j
  tk : t ≠ k
  jk : j ≠ k

private def chooseLeft {n : Nat} (o : Rows) (a b c : Fin n) : Choice n :=
  fun i => if i = o.t then a else if i = o.j then b else c

private theorem valueT {n : Nat} (o : Rows) (a b c : Fin n) :
    chooseLeft o a b c o.t = a := by simp [chooseLeft]

private theorem valueJ {n : Nat} (o : Rows) (a b c : Fin n) :
    chooseLeft o a b c o.j = b := by simp [chooseLeft,Ne.symm o.tj]

private theorem valueK {n : Nat} (o : Rows) (a b c : Fin n) :
    chooseLeft o a b c o.k = c := by simp [chooseLeft,Ne.symm o.tk,Ne.symm o.jk]

private theorem listedChoice {n : Nat} {L : ListAssignment (Fin n)} (o : Rows)
    {a b c : Fin n} (ha : a ∈ L (.left o.t)) (hb : b ∈ L (.left o.j))
    (hc : c ∈ L (.left o.k)) : ListedLeft L (chooseLeft o a b c) := by
  intro i
  rcases coverRows o.t o.j o.k i o.tj o.tk o.jk with e | e | e
  · subst i; rw [valueT]; exact ha
  · subst i; rw [valueJ]; exact hb
  · subst i; rw [valueK]; exact hc

private theorem usesChoice {n : Nat} (o : Rows) (a b c w : Fin n) :
    Uses (chooseLeft o a b c) w ↔ w = a ∨ w = b ∨ w = c := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h
    rcases coverRows o.t o.j o.k i o.tj o.tk o.jk with e | e | e
    · subst i; exact Or.inl (hi.symm.trans (valueT o a b c))
    · subst i; exact Or.inr (Or.inl (hi.symm.trans (valueJ o a b c)))
    · subst i; exact Or.inr (Or.inr (hi.symm.trans (valueK o a b c)))
  · intro h
    rcases h with h | h | h
    · exact ⟨o.t,(valueT o a b c).trans h.symm⟩
    · exact ⟨o.j,(valueJ o a b c).trans h.symm⟩
    · exact ⟨o.k,(valueK o a b c).trans h.symm⟩

private theorem noThreeInTwo {α : Type} {x y z u v : α}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hz : z = u ∨ z = v) :
    False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first
    | exact xy (hx.trans hy.symm)
    | exact xz (hx.trans hz.symm)
    | exact yz (hy.trans hz.symm)

-- An explicit four-position counting step, independent of the list colors.
private theorem twoMisses (P : Fin 4 → Prop)
    (banThree : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → P i → P j → P k → False) :
    ∃ i j : Fin 4, i ≠ j ∧ ¬ P i ∧ ¬ P j := by
  classical
  by_cases p0 : P 0 <;> by_cases p1 : P 1 <;>
    by_cases p2 : P 2 <;> by_cases p3 : P 3 <;>
    first
    | exact ⟨0,1,by decide,p0,p1⟩
    | exact ⟨0,2,by decide,p0,p2⟩
    | exact ⟨0,3,by decide,p0,p3⟩
    | exact ⟨1,2,by decide,p1,p2⟩
    | exact ⟨1,3,by decide,p1,p3⟩
    | exact ⟨2,3,by decide,p2,p3⟩
    | exact (banThree 0 1 2 (by decide) (by decide) (by decide) p0 p1 p2).elim
    | exact (banThree 0 1 3 (by decide) (by decide) (by decide) p0 p1 p3).elim
    | exact (banThree 0 2 3 (by decide) (by decide) (by decide) p0 p2 p3).elim
    | exact (banThree 1 2 3 (by decide) (by decide) (by decide) p1 p2 p3).elim

private theorem qualifiesFixed {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    (hD : D.length = 5) {x : Choice n} (t : Fin 3) (ht : Vertex.left t ∈ D)
    (hR : ∀ j : Fin 4, Vertex.right j ∈ D)
    (fixed : x t = r ⟨Vertex.left t,ht⟩)
    (different : ∀ i j : Fin 4,
      r ⟨Vertex.right i,hR i⟩ = r ⟨Vertex.right j,hR j⟩ → i = j)
    (u v : Fin n)
    (onlyTwo : ∀ i, Uses x (r ⟨Vertex.right i,hR i⟩) →
      r ⟨Vertex.right i,hR i⟩ = u ∨ r ⟨Vertex.right i,hR i⟩ = v) :
    Qualifies x D r := by
  have ban (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hi : Uses x (r ⟨Vertex.right i,hR i⟩))
      (hj : Uses x (r ⟨Vertex.right j,hR j⟩))
      (hk : Uses x (r ⟨Vertex.right k,hR k⟩)) : False :=
    noThreeInTwo (fun h => ij (different i j h)) (fun h => ik (different i k h))
      (fun h => jk (different j k h)) (onlyTwo i hi) (onlyTwo j hj) (onlyTwo k hk)
  obtain ⟨i,j,ij,ni,nj⟩ := twoMisses (fun i => Uses x (r ⟨Vertex.right i,hR i⟩)) ban
  let l := Vertex.left t
  let a := Vertex.right i
  let b := Vertex.right j
  have nd1 : ([b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.Pairwise.nil⟩
    intro e
    cases e
  have nd2 : ([a,b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nd1⟩
    intro e
    rcases List.mem_cons.mp e with e | e
    · change Vertex.right i = Vertex.right j at e
      injection e with he
      exact ij he
    · cases e
  have nd3 : ([l,a,b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nd2⟩
    intro e
    rcases List.mem_cons.mp e with e | e
    · change Vertex.left t = Vertex.right i at e
      cases e
    · rcases List.mem_cons.mp e with e | e
      · change Vertex.left t = Vertex.right j at e
        cases e
      · cases e
  refine ⟨[l,a,b],nd3, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with e | hw
    · subst w; exact ⟨ht,fixed⟩
    · rcases List.mem_cons.mp hw with e | hw
      · subst w; exact ⟨hR i,ni⟩
      · rcases List.mem_cons.mp hw with e | hw
        · subst w; exact ⟨hR j,nj⟩
        · cases hw
  · rw [hD]
    exact (by decide : (5 : Nat) ≤ 2 * 3)

private theorem entries {n : Nat} (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = 3) :
    ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have shape : ∃ a b c, l = [a,b,c] := by
    cases l with
    | nil => cases hl
    | cons a l =>
      cases l with
      | nil =>
        have bad : 0 = Nat.succ (Nat.succ 0) := Nat.succ.inj hl
        cases bad
      | cons b l =>
        cases l with
        | nil =>
          have bad : 0 = Nat.succ 0 := Nat.succ.inj (Nat.succ.inj hl)
          cases bad
        | cons c l =>
          cases l with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons d tail =>
            have bad : Nat.succ tail.length = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hl))
            cases bad
  obtain ⟨a,b,c,h⟩ := shape
  subst l
  obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
  have ma : a ∈ [a,b,c] := List.mem_cons.mpr (Or.inl rfl)
  have mb : b ∈ [a,b,c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mc : c ∈ [a,b,c] := List.mem_cons.mpr
    (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  refine ⟨a,b,c,ma,mb,mc, ?_, ?_, ?_⟩
  · intro e; exact ha (List.mem_cons.mpr (Or.inl e))
  · intro e; exact ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e))))
  · intro e; exact (List.nodup_cons.mp ht).1 (List.mem_cons.mpr (Or.inl e))

private theorem rowPair {n : Nat} (P : Fin n → Prop) (l : List (Fin n))
    (hn : l.Nodup) (hl : l.length = 3) :
    (∃ a b, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ P a ∧ P b) ∨
      (∃ a b, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ ¬ P a ∧ ¬ P b) := by
  classical
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := entries l hn hl
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;>
    first
    | exact Or.inl ⟨a,b,ma,mb,ab,ha,hb⟩
    | exact Or.inl ⟨a,c,ma,mc,ac,ha,hc⟩
    | exact Or.inl ⟨b,c,mb,mc,bc,hb,hc⟩
    | exact Or.inr ⟨a,b,ma,mb,ab,ha,hb⟩
    | exact Or.inr ⟨a,c,ma,mc,ac,ha,hc⟩
    | exact Or.inr ⟨b,c,mb,mc,bc,hb,hc⟩

private def table3 {α : Type} (a b c : α) : Fin 3 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))

private def table5 {α : Type} (a b c d e : α) : Fin 5 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0))))

private theorem table5Injective {α : Type} {a b c d e : α}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ∀ i j, table5 a b c d e i = table5 a b c d e j → i = j := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals
    intro h
    first
    | rfl
    | exact (ab h).elim
    | exact (ab h.symm).elim
    | exact (ac h).elim
    | exact (ac h.symm).elim
    | exact (ad h).elim
    | exact (ad h.symm).elim
    | exact (ae h).elim
    | exact (ae h.symm).elim
    | exact (bc h).elim
    | exact (bc h.symm).elim
    | exact (bd h).elim
    | exact (bd h.symm).elim
    | exact (be h).elim
    | exact (be h.symm).elim
    | exact (cd h).elim
    | exact (cd h.symm).elim
    | exact (ce h).elim
    | exact (ce h.symm).elim
    | exact (de h).elim
    | exact (de h.symm).elim

private theorem neverFiveRight {n : Nat} (r : Fin 4 → Fin n) (colors : Fin 5 → Fin n)
    (sep : ∀ i j, colors i = colors j → i = j)
    (occurs : ∀ i, ∃ k, r k = colors i) : False := by
  let pick : Fin 5 → Fin 4 := fun i => Classical.choose (occurs i)
  have spec (i : Fin 5) : r (pick i) = colors i := Classical.choose_spec (occurs i)
  refine noFiveIntoFour ⟨pick, ?_⟩
  intro i j h
  apply sep i j
  exact (spec i).symm.trans ((congrArg r h).trans (spec j))

private def partA : Fin 5 → Bool := table5 false false false true true
private def partB : Fin 5 → Fin 3 := table5 0 1 2 0 1

private theorem distinctKeys : ∀ i j : Fin 5,
    partA i = partA j → partB i = partB j → i = j := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private def table2 {α : Type} (a b : α) : Bool → α
  | false => a
  | true => b

private theorem inj2 {n : Nat} {a b : Fin n} (ab : a ≠ b) :
    ∀ i j, table2 a b i = table2 a b j → i = j := by
  intro i j h
  cases i <;> cases j <;> simp_all [table2,Ne.symm ab]

private theorem inj3 {n : Nat} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ∀ i j, table3 a b c i = table3 a b c j → i = j := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals
    intro h
    first
    | rfl
    | exact (ab h).elim
    | exact (ab h.symm).elim
    | exact (ac h).elim
    | exact (ac h.symm).elim
    | exact (bc h).elim
    | exact (bc h.symm).elim

private theorem rectangle {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (o : Rows) (a : Fin n)
    (la : a ∈ L (.left o.t)) (noJ : a ∉ L (.left o.j)) (noK : a ∉ L (.left o.k))
    (disjoint : ∀ s, s ∈ L (.left o.j) → s ∈ L (.left o.k) → False)
    (bs : Bool → Fin n) (cs : Fin 3 → Fin n)
    (bj : ∀ b, bs b ∈ L (.left o.j)) (ck : ∀ c, cs c ∈ L (.left o.k))
    (bInj : ∀ i j, bs i = bs j → i = j) (cInj : ∀ i j, cs i = cs j → i = j)
    (good : ∀ b c, Qualifies (chooseLeft o a (bs b) (cs c)) D r) : Certificate L D r := by
  let xs : Fin 5 → Choice n := fun m => chooseLeft o a (bs (partA m)) (cs (partB m))
  refine Or.inr ⟨xs, ?_, fun m => listedChoice o la (bj (partA m)) (ck (partB m)),
    fun m => good (partA m) (partB m)⟩
  intro i j eq
  apply distinctKeys i j
  · apply bInj
    have h : Uses (xs i) (bs (partA i)) := ⟨o.j,valueJ o _ _ _⟩
    rcases (usesChoice o _ _ _ _).mp ((eq _).mp h) with e | e | e
    · have ma := bj (partA i)
      rw [e] at ma
      exact (noJ ma).elim
    · exact e
    · have ma := bj (partA i)
      have mb := ck (partB j)
      rw [← e] at mb
      exact (disjoint _ ma mb).elim
  · apply cInj
    have h : Uses (xs i) (cs (partB i)) := ⟨o.k,valueK o _ _ _⟩
    rcases (usesChoice o _ _ _ _).mp ((eq _).mp h) with e | e | e
    · have ma := ck (partB i)
      rw [e] at ma
      exact (noK ma).elim
    · have ma := ck (partB i)
      have mb := bj (partA j)
      rw [← e] at mb
      exact (disjoint _ mb ma).elim
    · exact e

private theorem rectangleAtRow {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (o : Rows) (a b0 b1 : Fin n) (ne : b0 ≠ b1)
    (la : a ∈ L (.left o.t)) (lb0 : b0 ∈ L (.left o.j)) (lb1 : b1 ∈ L (.left o.j))
    (noJ : a ∉ L (.left o.j)) (noK : a ∉ L (.left o.k))
    (disjoint : ∀ s, s ∈ L (.left o.j) → s ∈ L (.left o.k) → False)
    (good : ∀ v, v ∈ L (.left o.k) →
      Qualifies (chooseLeft o a b0 v) D r ∧ Qualifies (chooseLeft o a b1 v) D r) :
    Certificate L D r := by
  obtain ⟨c0,c1,c2,lc0,lc1,lc2,n01,n02,n12⟩ :=
    entries _ (hL (.left o.k)).1 (hL (.left o.k)).2
  let cs := table3 c0 c1 c2
  have mem (s : Fin 3) : cs s ∈ L (.left o.k) :=
    all3 (P := fun i => cs i ∈ L (.left o.k)) lc0 lc1 lc2 s
  refine rectangle o a la noJ noK disjoint (table2 b0 b1) cs ?_ mem (inj2 ne)
    (inj3 n01 n02 n12) ?_
  · intro b
    cases b
    · exact lb0
    · exact lb1
  · intro b c
    cases b
    · exact (good (cs c) (mem c)).1
    · exact (good (cs c) (mem c)).2

/-- Total five, (1,4), pattern 1111, on the original request domain. -/
theorem fourDistinctRight1111 {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (hr : ValidRequest L D r) (hD : D.length = 5)
    (t : Fin 3) (ht : Vertex.left t ∈ D)
    (hR : ∀ j : Fin 4, Vertex.right j ∈ D)
    (different : ∀ i j : Fin 4,
      r ⟨Vertex.right i,hR i⟩ = r ⟨Vertex.right j,hR j⟩ → i = j) :
    Certificate L D r := by
  classical
  let a := r ⟨Vertex.left t,ht⟩
  let rho (i : Fin 4) := r ⟨Vertex.right i,hR i⟩
  let RightColor (z : Fin n) : Prop := ∃ i : Fin 4, rho i = z
  have la : a ∈ L (.left t) := hr ⟨Vertex.left t,ht⟩
  obtain ⟨j,k,tj,tk,jk⟩ := thirdRows t
  let o : Rows := ⟨t,j,k,tj,tk,jk⟩
  have score (s : Rows) (st : s.t = t) (b c u v : Fin n)
      (restrictColors : ∀ z, RightColor z → (z = a ∨ z = b ∨ z = c) → z = u ∨ z = v) :
      Qualifies (chooseLeft s a b c) D r := by
    have fixed : chooseLeft s a b c t = a := by
      calc
        chooseLeft s a b c t = chooseLeft s a b c s.t :=
          congrArg (chooseLeft s a b c) st.symm
        _ = a := valueT s a b c
    apply qualifiesFixed hD t ht hR fixed different u v
    intro i hi
    exact restrictColors (rho i) ⟨i,rfl⟩ ((usesChoice s a b c (rho i)).mp hi)
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have noJ : a ∉ L (.left j) := by
      intro aj
      obtain ⟨c,_,_,mc,_,_,_,_,_⟩ := entries _ (hL (.left k)).1 (hL (.left k)).2
      let x := chooseLeft o a a c
      have sh : Short x := shortAt x t j tj ((valueT o a a c).trans (valueJ o a a c).symm)
      have qx : Qualifies x D r := by
        apply score o rfl a c a c
        intro z _ h
        rcases h with he | he | he
        · exact Or.inl he
        · exact Or.inl he
        · exact Or.inr he
      exact short ⟨x,listedChoice o la aj mc,sh,qx⟩
    have noK : a ∉ L (.left k) := by
      intro ak
      obtain ⟨b,_,_,mb,_,_,_,_,_⟩ := entries _ (hL (.left j)).1 (hL (.left j)).2
      let x := chooseLeft o a b a
      have sh : Short x := shortAt x t k tk ((valueT o a b a).trans (valueK o a b a).symm)
      have qx : Qualifies x D r := by
        apply score o rfl b a a b
        intro z _ h
        rcases h with he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · exact Or.inl he
      exact short ⟨x,listedChoice o la mb ak,sh,qx⟩
    have disjoint (z : Fin n) (mj : z ∈ L (.left j)) (mk : z ∈ L (.left k)) : False := by
      let x := chooseLeft o a z z
      have sh : Short x := shortAt x j k jk ((valueJ o a z z).trans (valueK o a z z).symm)
      have qx : Qualifies x D r := by
        apply score o rfl z z a z
        intro w _ h
        rcases h with he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · exact Or.inr he
      exact short ⟨x,listedChoice o la mj mk,sh,qx⟩
    have scoreSafe (s : Rows) (st : s.t = t) (b c : Fin n) (safe : ¬ RightColor b) :
        Qualifies (chooseLeft s a b c) D r := by
      apply score s st b c a c
      intro z hz h
      rcases h with he | he | he
      · exact Or.inl he
      · have hb : RightColor b := by rw [← he]; exact hz
        exact (safe hb).elim
      · exact Or.inr he
    by_cases aRight : RightColor a
    · let twoRight (i : Fin 3) : Prop :=
        ∃ b c, b ∈ L (.left i) ∧ c ∈ L (.left i) ∧ b ≠ c ∧ RightColor b ∧ RightColor c
      let twoSafe (i : Fin 3) : Prop :=
        ∃ b c, b ∈ L (.left i) ∧ c ∈ L (.left i) ∧ b ≠ c ∧ ¬ RightColor b ∧ ¬ RightColor c
      have safeRow : twoSafe j ∨ twoSafe k := by
        rcases rowPair RightColor _ (hL (.left j)).1 (hL (.left j)).2 with hj | hj
        · rcases rowPair RightColor _ (hL (.left k)).1 (hL (.left k)).2 with hk | hk
          · have rj : twoRight j := hj
            have rk : twoRight k := hk
            obtain ⟨b,c,mb,mc,bc,rb,rc⟩ := rj
            obtain ⟨d,e,md,me,de,rd,re⟩ := rk
            have aNeJ (z : Fin n) (mz : z ∈ L (.left j)) : a ≠ z := by
              intro h
              apply noJ
              rw [h]
              exact mz
            have aNeK (z : Fin n) (mz : z ∈ L (.left k)) : a ≠ z := by
              intro h
              apply noK
              rw [h]
              exact mz
            have apart (u v : Fin n) (mu : u ∈ L (.left j)) (mv : v ∈ L (.left k)) :
                u ≠ v := by
              intro h
              apply disjoint u mu
              rw [h]
              exact mv
            have sep : ∀ i j, table5 a b c d e i = table5 a b c d e j → i = j :=
              table5Injective (aNeJ b mb) (aNeJ c mc) (aNeK d md) (aNeK e me)
                bc (apart b d mb md) (apart b e mb me) (apart c d mc md) (apart c e mc me) de
            have present : ∀ i, RightColor (table5 a b c d e i) :=
              all5 (P := fun i => RightColor (table5 a b c d e i)) aRight rb rc rd re
            exact (neverFiveRight rho (table5 a b c d e) sep present).elim
          · exact Or.inr hk
        · exact Or.inl hj
      rcases safeRow with hj | hk
      · obtain ⟨b0,b1,mb0,mb1,bne,nb0,nb1⟩ := hj
        exact rectangleAtRow hL o a b0 b1 bne la mb0 mb1 noJ noK disjoint
          (fun v _ => ⟨scoreSafe o rfl b0 v nb0,scoreSafe o rfl b1 v nb1⟩)
      · obtain ⟨b0,b1,mb0,mb1,bne,nb0,nb1⟩ := hk
        let flip : Rows := ⟨t,k,j,tk,tj,Ne.symm jk⟩
        exact rectangleAtRow hL flip a b0 b1 bne la mb0 mb1 noK noJ
          (fun z mk mj => disjoint z mj mk)
          (fun v _ => ⟨scoreSafe flip rfl b0 v nb0,scoreSafe flip rfl b1 v nb1⟩)
    · have outsideScore (b c : Fin n) : Qualifies (chooseLeft o a b c) D r := by
        apply score o rfl b c b c
        intro z hz h
        rcases h with he | he | he
        · have ha : RightColor a := by rw [← he]; exact hz
          exact (aRight ha).elim
        · exact Or.inl he
        · exact Or.inr he
      obtain ⟨b0,b1,_,mb0,mb1,_,bne,_,_⟩ := entries _ (hL (.left j)).1 (hL (.left j)).2
      exact rectangleAtRow hL o a b0 b1 bne la mb0 mb1 noJ noK disjoint
        (fun v _ => ⟨outsideScore b0 v,outsideScore b1 v⟩)

end FlexK34.FiveOneFourDistinct
