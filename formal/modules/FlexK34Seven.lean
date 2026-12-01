import FlexK34OddSmall

/-! Private, unchecked seven-request case candidates. -/
namespace FlexK34.Seven

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

/-- The original seven requested vertices; right slots permit case-specific ordering. -/
structure Instance {n : Nat} (L : ListAssignment (Fin n))
    (D : List Vertex) (r : Request (Fin n) D) where
  hL : ThreeElementLists L
  hr : ValidRequest L D r
  len : D.length = 7
  leftMem : ∀ i : Fin 3, Vertex.left i ∈ D
  rightIndex : Fin 4 → Fin 4
  rightInj : ∀ i j, rightIndex i = rightIndex j → i = j
  rightMem : ∀ i : Fin 4, Vertex.right (rightIndex i) ∈ D

private theorem leftNe {i j : Fin 3} (h : i ≠ j) : Vertex.left i ≠ Vertex.left j := by
  intro e
  injection e with he
  exact h he

private theorem originalRightNe {i j : Fin 4} (h : i ≠ j) : Vertex.right i ≠ Vertex.right j := by
  intro e
  injection e with he
  exact h he

private theorem leftRightNe (i : Fin 3) (j : Fin 4) : Vertex.left i ≠ Vertex.right j := by
  intro h
  cases h

private theorem onlyOne {v w : Vertex} (h : v ∈ [w]) : v = w := by
  rcases List.mem_cons.mp h with h | h
  · exact h
  · cases h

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

private theorem thirdRow : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by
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

private theorem coverRows : ∀ i j k t : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    t = i ∨ t = j ∨ t = k := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals decide

private theorem collision {n : Nat} (x : Choice n) :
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
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

private def put {n : Nat} (o : Rows) (a b c : Fin n) : Choice n :=
  fun t => if t = o.i then a else if t = o.j then b else c

private theorem atI {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.i = a := by simp [put]
private theorem atJ {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.j = b := by
  simp [put,Ne.symm o.ij]
private theorem atK {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.k = c := by
  simp [put,Ne.symm o.ik,Ne.symm o.jk]

private theorem putListed {n : Nat} {L : ListAssignment (Fin n)} (o : Rows)
    {a b c : Fin n} (ha : a ∈ L (.left o.i)) (hb : b ∈ L (.left o.j))
    (hc : c ∈ L (.left o.k)) : ListedLeft L (put o a b c) := by
  intro t
  rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
  · subst t; rw [atI]; exact ha
  · subst t; rw [atJ]; exact hb
  · subst t; rw [atK]; exact hc

private theorem putUses {n : Nat} (o : Rows) {a b c t : Fin n} :
    Uses (put o a b c) t → t = a ∨ t = b ∨ t = c := by
  intro h
  obtain ⟨i,hi⟩ := h
  rcases coverRows o.i o.j o.k i o.ij o.ik o.jk with e | e | e
  · subst i; exact Or.inl (hi.symm.trans (atI o _ _ _))
  · subst i; exact Or.inr (Or.inl (hi.symm.trans (atJ o _ _ _)))
  · subst i; exact Or.inr (Or.inr (hi.symm.trans (atK o _ _ _)))

private theorem putAvoid {n : Nat} (o : Rows) {a b c t : Fin n}
    (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) : ¬ Uses (put o a b c) t := by
  intro h
  rcases putUses o h with e | e | e
  · exact ha e.symm
  · exact hb e.symm
  · exact hc e.symm

-- A three-entry row has a color outside any specified pair.
private theorem avoidTwo {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) (c d : Fin n) :
    ∃ v, v ∈ L (.left i) ∧ v ≠ c ∧ v ≠ d := by
  let fixed : ListAssignment (Fin n) := fun _ => L (.left i)
  let x : Choice n := fun j => if j = 0 then c else d
  have s : Short x := Or.inr (Or.inr (show x 1 = x 2 from rfl))
  obtain ⟨v,hv,hn⟩ := shortHasRoom (L := fixed) (fun _ => hL (.left i)) s 0
  refine ⟨v,hv, ?_, ?_⟩
  · intro e; exact hn ⟨0,e.symm⟩
  · intro e; exact hn ⟨1,e.symm⟩

private theorem avoidOne {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) (c : Fin n) :
    ∃ u v, u ∈ L (.left i) ∧ v ∈ L (.left i) ∧ u ≠ c ∧ v ≠ c ∧ u ≠ v := by
  obtain ⟨u,hu,huc,_⟩ := avoidTwo hL i c c
  obtain ⟨v,hv,hvc,hvu⟩ := avoidTwo hL i c u
  exact ⟨u,v,hu,hv,huc,hvc,Ne.symm hvu⟩

private def Same {n : Nat} (x y : Choice n) : Prop := ∀ c, Uses x c ↔ Uses y c

private def pair {n : Nat} (a b : Fin n) : Bool → Fin n
  | false => a
  | true => b

private theorem pairInj {n : Nat} {a b : Fin n} (ne : a ≠ b) (i j : Bool)
    (h : pair a b i = pair a b j) : i = j := by
  cases i <;> cases j <;> simp_all [pair,Ne.symm ne]

private def keyJ (i : Fin 5) : Bool := decide (i = 1 ∨ i = 3)
private def keyK (i : Fin 5) : Bool := decide (i = 2 ∨ i = 3)

private theorem keyInj : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 →
    keyJ i = keyJ j → keyK i = keyK j → i = j := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem fixedBanWithExtra {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (o : Rows) (a c : Fin n) (ma : a ∈ L (.left o.i)) (ac : a ≠ c)
    (qual : ∀ x : Choice n, x o.i = a → ¬ Uses x c → Qualifies x D r)
    (noShort : ∀ x, ListedLeft L x → Qualifies x D r → ¬ Short x)
    (extra : Choice n) (le : ListedLeft L extra) (qe : Qualifies extra D r)
    (fresh : ∀ x : Choice n, x o.i = a → ¬ Uses x c → ¬ Same x extra) :
    Certificate L D r := by
  obtain ⟨b0,b1,mb0,mb1,nb0,nb1,bne⟩ := avoidOne hL o.j c
  obtain ⟨d0,d1,md0,md1,nd0,nd1,dne⟩ := avoidOne hL o.k c
  let bj := pair b0 b1
  let dk := pair d0 d1
  have jb (u : Bool) : bj u ∈ L (.left o.j) ∧ bj u ≠ c := by
    cases u
    · exact ⟨mb0,nb0⟩
    · exact ⟨mb1,nb1⟩
  have kd (v : Bool) : dk v ∈ L (.left o.k) ∧ dk v ≠ c := by
    cases v
    · exact ⟨md0,nd0⟩
    · exact ⟨md1,nd1⟩
  let core (u v : Bool) := put o a (bj u) (dk v)
  have lc (u v : Bool) : ListedLeft L (core u v) := putListed o ma (jb u).1 (kd v).1
  have fc (u v : Bool) : core u v o.i = a := atI o _ _ _
  have nc (u v : Bool) : ¬ Uses (core u v) c := putAvoid o ac (jb u).2 (kd v).2
  have qc (u v : Bool) : Qualifies (core u v) D r := qual _ (fc u v) (nc u v)
  have distinctJ (u : Bool) : bj u ≠ a := by
    intro h
    have e : core u false o.i = core u false o.j :=
      (fc u false).trans (h.symm.trans (atJ o _ _ _).symm)
    exact noShort _ (lc u false) (qc u false) (collision _ o.i o.j o.ij e)
  have distinctK (v : Bool) : dk v ≠ a := by
    intro h
    have e : core false v o.i = core false v o.k :=
      (fc false v).trans (h.symm.trans (atK o _ _ _).symm)
    exact noShort _ (lc false v) (qc false v) (collision _ o.i o.k o.ik e)
  have apart (u v : Bool) : bj u ≠ dk v := by
    intro h
    have e : core u v o.j = core u v o.k := (atJ o _ _ _).trans (h.trans (atK o _ _ _).symm)
    exact noShort _ (lc u v) (qc u v) (collision _ o.j o.k o.jk e)
  have keys (u v u' v' : Bool) (h : Same (core u v) (core u' v')) : u = u' ∧ v = v' := by
    constructor
    · apply pairInj bne
      have hu : Uses (core u v) (bj u) := ⟨o.j,atJ o _ _ _⟩
      rcases putUses o ((h _).mp hu) with e | e | e
      · exact (distinctJ u e).elim
      · exact e
      · exact (apart u v' e).elim
    · apply pairInj dne
      have hu : Uses (core u v) (dk v) := ⟨o.k,atK o _ _ _⟩
      rcases putUses o ((h _).mp hu) with e | e | e
      · exact (distinctK v e).elim
      · exact (apart u' v e.symm).elim
      · exact e
  let xs : Fin 5 → Choice n := fun m => if m = 4 then extra else core (keyJ m) (keyK m)
  have je (m : Fin 5) (hm : m = 4) : xs m = extra := by simp [xs,hm]
  have jc (m : Fin 5) (hm : m ≠ 4) : xs m = core (keyJ m) (keyK m) := by simp [xs,hm]
  have allGood (m : Fin 5) : ListedLeft L (xs m) ∧ Qualifies (xs m) D r := by
    by_cases hm : m = 4
    · rw [je m hm]; exact ⟨le,qe⟩
    · rw [jc m hm]; exact ⟨lc _ _,qc _ _⟩
  refine Or.inr ⟨xs, ?_,fun m => (allGood m).1,fun m => (allGood m).2⟩
  intro m k eq
  change Same (xs m) (xs k) at eq
  by_cases hm : m = 4
  · by_cases hk : k = 4
    · exact hm.trans hk.symm
    · rw [je m hm,jc k hk] at eq
      exact (fresh _ (fc _ _) (nc _ _) (fun t => (eq t).symm)).elim
  · by_cases hk : k = 4
    · rw [jc m hm,je k hk] at eq
      exact (fresh _ (fc _ _) (nc _ _) eq).elim
    · rw [jc m hm,jc k hk] at eq
      obtain ⟨h1,h2⟩ := keys _ _ _ _ eq
      exact keyInj m k hm hk h1 h2


private theorem otherRows : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine all3 ?_ ?_ ?_
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private def changeAt {n : Nat} (x : Choice n) (i : Fin 3) (z : Fin n) : Choice n :=
  fun j => if j = i then z else x j

private theorem changed {n : Nat} (x : Choice n) (i : Fin 3) (z : Fin n) :
    changeAt x i z i = z := by simp [changeAt]

private theorem unchanged {n : Nat} (x : Choice n) {i j : Fin 3} (z : Fin n) (ne : j ≠ i) :
    changeAt x i z j = x j := by simp [changeAt,ne]

private theorem changeListed {n : Nat} {L : ListAssignment (Fin n)} {x : Choice n}
    (lx : ListedLeft L x) {i : Fin 3} {z : Fin n} (mz : z ∈ L (.left i)) :
    ListedLeft L (changeAt x i z) := by
  intro j
  by_cases e : j = i
  · subst j; rw [changed]; exact mz
  · rw [unchanged x z e]; exact lx j

private theorem changeAvoid {n : Nat} {x : Choice n} {i : Fin 3} {z c : Fin n}
    (nz : z ≠ c) (rest : ∀ j, j ≠ i → x j ≠ c) : ¬ Uses (changeAt x i z) c := by
  intro h
  obtain ⟨j,h⟩ := h
  by_cases eq : j = i
  · subst j
    exact nz ((changed x i z).symm.trans h)
  · exact rest j eq ((unchanged x z eq).symm.trans h)


namespace Instance

def a {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) (i : Fin 3) : Fin n := r ⟨Vertex.left i,I.leftMem i⟩

def b {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) (i : Fin 4) : Fin n := r ⟨Vertex.right (I.rightIndex i),I.rightMem i⟩

theorem listedA {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : ListedLeft L I.a :=
  fun i => I.hr ⟨Vertex.left i,I.leftMem i⟩

theorem rightNe {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) {i j : Fin 4} (ij : i ≠ j) :
    Vertex.right (I.rightIndex i) ≠ Vertex.right (I.rightIndex j) :=
  originalRightNe (fun h => ij (I.rightInj i j h))

end Instance

private theorem consNodup {u : Vertex} {vs : List Vertex}
    (n : ∀ v, v ∈ vs → u ≠ v) (nd : vs.Nodup) : (u :: vs).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,nd⟩
  intro h
  exact n u h rfl

private theorem fourMatches {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 7) (a b c d : Vertex)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (pa : PotentialMatch x a (r ⟨a,ha⟩)) (pb : PotentialMatch x b (r ⟨b,hb⟩))
    (pc : PotentialMatch x c (r ⟨c,hc⟩)) (pd : PotentialMatch x d (r ⟨d,hd⟩)) :
    Qualifies x D r := by
  have one : ([d] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.Pairwise.nil⟩
    intro h
    cases h
  have two : ([c,d] : List Vertex).Nodup := by
    refine consNodup ?_ one
    intro v h
    have e := onlyOne h
    subst v
    exact cd
  have three : ([b,c,d] : List Vertex).Nodup := by
    refine consNodup ?_ two
    intro v h
    rcases List.mem_cons.mp h with h | h
    · subst v; exact bc
    · have e := onlyOne h
      subst v; exact bd
  have all : ([a,b,c,d] : List Vertex).Nodup := by
    refine consNodup ?_ three
    intro v h
    rcases List.mem_cons.mp h with h | h
    · subst v; exact ab
    · rcases List.mem_cons.mp h with h | h
      · subst v; exact ac
      · have e := onlyOne h
        subst v; exact ad
  refine ⟨[a,b,c,d],all, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with e | hv
    · subst v; exact ⟨ha,pa⟩
    · rcases List.mem_cons.mp hv with e | hv
      · subst v; exact ⟨hb,pb⟩
      · rcases List.mem_cons.mp hv with e | hv
        · subst v; exact ⟨hc,pc⟩
        · have e := onlyOne hv
          subst v; exact ⟨hd,pd⟩
  · rw [hD]
    exact (by decide : (7 : Nat) ≤ 2 * 4)

private theorem scoreZeroFour {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n)
    (h : ∀ i, ¬ Uses x (I.b i)) : Qualifies x D r :=
  fourMatches I.len (.right (I.rightIndex 0)) (.right (I.rightIndex 1))
    (.right (I.rightIndex 2)) (.right (I.rightIndex 3))
    (I.rightNe (by decide)) (I.rightNe (by decide)) (I.rightNe (by decide))
    (I.rightNe (by decide)) (I.rightNe (by decide)) (I.rightNe (by decide))
    (I.rightMem 0) (I.rightMem 1) (I.rightMem 2) (I.rightMem 3) (h 0) (h 1) (h 2) (h 3)

private theorem scoreOneThree {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n) (i : Fin 3)
    (fix : x i = I.a i) (p q s : Fin 4) (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s)
    (mp : ¬ Uses x (I.b p)) (mq : ¬ Uses x (I.b q)) (ms : ¬ Uses x (I.b s)) :
    Qualifies x D r :=
  fourMatches I.len (.left i) (.right (I.rightIndex p)) (.right (I.rightIndex q))
    (.right (I.rightIndex s)) (leftRightNe i _) (leftRightNe i _) (leftRightNe i _)
    (I.rightNe pq) (I.rightNe ps) (I.rightNe qs)
    (I.leftMem i) (I.rightMem p) (I.rightMem q) (I.rightMem s) fix mp mq ms

private theorem scoreTwoTwo {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n)
    (i j : Fin 3) (ij : i ≠ j) (fi : x i = I.a i) (fj : x j = I.a j)
    (p q : Fin 4) (pq : p ≠ q) (mp : ¬ Uses x (I.b p)) (mq : ¬ Uses x (I.b q)) :
    Qualifies x D r :=
  fourMatches I.len (.left i) (.left j) (.right (I.rightIndex p)) (.right (I.rightIndex q))
    (leftNe ij) (leftRightNe i _) (leftRightNe i _) (leftRightNe j _) (leftRightNe j _) (I.rightNe pq)
    (I.leftMem i) (I.leftMem j) (I.rightMem p) (I.rightMem q) fi fj mp mq

theorem scoreThreeOne {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (p : Fin 4)
    (miss : ¬ Uses I.a (I.b p)) : Qualifies I.a D r :=
  fourMatches I.len (.left 0) (.left 1) (.left 2) (.right (I.rightIndex p))
    (leftNe (by decide)) (leftNe (by decide)) (leftRightNe 0 _)
    (leftNe (by decide)) (leftRightNe 1 _) (leftRightNe 2 _)
    (I.leftMem 0) (I.leftMem 1) (I.leftMem 2) (I.rightMem p) rfl rfl rfl miss

private theorem rescore {n : Nat} {L : ListAssignment (Fin n)}
    {E D : List Vertex} {small : Request (Fin n) E} {r : Request (Fin n) D}
    (lift : ∀ x : Choice n, Qualifies x E small → Qualifies x D r)
    (cert : Certificate L E small) : Certificate L D r := by
  rcases cert with ⟨x,lx,sx,qx⟩ | ⟨xs,different,listed,qualified⟩
  · exact Or.inl ⟨x,lx,sx,lift x qx⟩
  · exact Or.inr ⟨xs,different,listed,fun m => lift (xs m) (qualified m)⟩

private theorem avoidTwoEverywhere {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (c d : Fin n) :
    ∃ x : Choice n, ListedLeft L x ∧ ¬ Uses x c ∧ ¬ Uses x d := by
  let x : Choice n := fun i => Classical.choose (avoidTwo hL i c d)
  have props (i : Fin 3) : x i ∈ L (.left i) ∧ x i ≠ c ∧ x i ≠ d :=
    Classical.choose_spec (avoidTwo hL i c d)
  refine ⟨x,fun i => (props i).1, ?_, ?_⟩
  · intro h; obtain ⟨i,hi⟩ := h; exact (props i).2.1 hi
  · intro h; obtain ⟨i,hi⟩ := h; exact (props i).2.2 hi

/-- Pattern 4. A one-request ban is rescored as four original right matches. -/
theorem fourEqual {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (same : ∀ j, I.b j = I.b 0) :
    Certificate L D r := by
  let v := Vertex.right (I.rightIndex 0)
  let E : List Vertex := [v]
  let small : Request (Fin n) E := fun _ => I.b 0
  have cert : Certificate L E small :=
    oneRight I.hL rfl (I.rightIndex 0) (List.mem_cons.mpr (Or.inl rfl))
  refine rescore ?_ cert
  intro x qx
  obtain ⟨S,_,hm,hcount⟩ := qx
  cases S with
  | nil => exact ((by decide : ¬ ((1 : Nat) ≤ 2 * 0)) hcount).elim
  | cons w tail =>
    obtain ⟨hw,hmatch⟩ := hm w (List.mem_cons.mpr (Or.inl rfl))
    have eq : w = v := onlyOne hw
    subst w
    have miss : ¬ Uses x (I.b 0) := hmatch
    apply scoreZeroFour I x
    intro j
    rw [same j]
    exact miss

private theorem scoreTriple {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (b1 : I.b 1 = I.b 0)
    (b2 : I.b 2 = I.b 0) (x : Choice n) (i : Fin 3) (fix : x i = I.a i)
    (avoidsFirstRightColor : ¬ Uses x (I.b 0)) : Qualifies x D r := by
  have n1 : ¬ Uses x (I.b 1) := by rw [b1]; exact avoidsFirstRightColor
  have n2 : ¬ Uses x (I.b 2) := by rw [b2]; exact avoidsFirstRightColor
  exact scoreOneThree I x i fix 0 1 2 (by decide) (by decide) (by decide) avoidsFirstRightColor n1 n2

/-- Pattern 31. The triple occupies the first three right slots. -/
theorem tripleAndSingle {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (b1 : I.b 1 = I.b 0)
    (b2 : I.b 2 = I.b 0) (cd : I.b 0 ≠ I.b 3) : Certificate L D r := by
  classical
  let c := I.b 0
  let d := I.b 3
  have nq (x : Choice n) (i : Fin 3) (fi : x i = I.a i) (nc : ¬ Uses x c) :
      Qualifies x D r := scoreTriple I b1 b2 x i fi nc
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (lx : ListedLeft L x) (qx : Qualifies x D r) : ¬ Short x :=
      fun sh => short ⟨x,lx,sh,qx⟩
    have found : ∃ i, I.a i ≠ c := by
      by_cases h : ∃ i, I.a i ≠ c
      · exact h
      · have all (i : Fin 3) : I.a i = c := by
          by_cases hh : I.a i = c
          · exact hh
          · exact (h ⟨i,hh⟩).elim
        have sh : Short I.a := Or.inl ((all 0).trans (all 1).symm)
        have nv : ¬ Uses I.a d := by
          intro hu
          obtain ⟨i,hi⟩ := hu
          exact cd ((all i).symm.trans hi)
        exact (short ⟨I.a,I.listedA,sh,scoreThreeOne I 3 nv⟩).elim
    obtain ⟨i,ic⟩ := found
    have extra :
        ∃ o : Rows, o.i = i ∧ ∃ x, ListedLeft L x ∧ Qualifies x D r ∧
          ∀ y : Choice n, y i = I.a i → ¬ Uses y c → ¬ Same y x := by
      by_cases second : ∃ j : Fin 3, j ≠ i ∧ I.a j ≠ c
      · obtain ⟨j,ji,jc⟩ := second
        obtain ⟨k,ik,jk⟩ := thirdRow i j (Ne.symm ji)
        let o : Rows := ⟨i,j,k,Ne.symm ji,ik,jk⟩
        obtain ⟨v,mv,vc,_⟩ := avoidTwo I.hL k c c
        let base := put o (I.a i) (I.a j) v
        have lb : ListedLeft L base := putListed o (I.listedA i) (I.listedA j) mv
        have qb : Qualifies base D r := nq base i (atI o _ _ _) (putAvoid o ic jc vc)
        have ja : I.a j ≠ I.a i := by
          intro h
          exact ns base lb qb (collision base i j o.ij
            ((atI o _ _ _).trans (h.symm.trans (atJ o _ _ _).symm)))
        have va : v ≠ I.a i := by
          intro h
          exact ns base lb qb (collision base i k o.ik
            ((atI o _ _ _).trans (h.symm.trans (atK o _ _ _).symm)))
        obtain ⟨u,mu,uc,ua⟩ := avoidTwo I.hL i c (I.a i)
        let x := put o u (I.a j) v
        refine ⟨o,rfl,x,putListed o mu (I.listedA j) mv,
          nq x j (atJ o _ _ _) (putAvoid o uc jc vc), ?_⟩
        intro y fix _ eq
        exact putAvoid o ua ja va ((eq (I.a i)).mp ⟨i,fix⟩)
      · have other (j : Fin 3) (ne : j ≠ i) : I.a j = c := by
          by_cases h : I.a j = c
          · exact h
          · exact (second ⟨j,ne,h⟩).elim
        obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
        let o : Rows := ⟨i,j,k,ij,ik,jk⟩
        by_cases ad : I.a i = d
        · obtain ⟨x,lx,nc,nd⟩ := avoidTwoEverywhere I.hL c d
          have all (t : Fin 4) : ¬ Uses x (I.b t) := by
            refine Fin.cases nc (fun j => ?_) t
            refine Fin.cases ?_ (fun k => ?_) j
            · change ¬ Uses x (I.b 1)
              rw [b1]; exact nc
            · refine Fin.cases ?_ (fun l => ?_) k
              · change ¬ Uses x (I.b 2)
                rw [b2]; exact nc
              · exact Fin.cases nd (fun z => Fin.elim0 z) l
          refine ⟨o,rfl,x,lx,scoreZeroFour I x all, ?_⟩
          intro y fix _ eq
          exact nd ((eq d).mp ⟨i,fix.trans ad⟩)
        · have sh : Short I.a := collision I.a j k jk
            ((other j (Ne.symm ij)).trans (other k (Ne.symm ik)).symm)
          have nd : ¬ Uses I.a d := by
            intro h
            obtain ⟨t,ht⟩ := h
            by_cases ti : t = i
            · subst t; exact ad ht
            · exact cd ((other t ti).symm.trans ht)
          exact (short ⟨I.a,I.listedA,sh,scoreThreeOne I 3 nd⟩).elim
    obtain ⟨o,oi,x,lx,qx,sep⟩ := extra
    have ml : I.a i ∈ L (.left o.i) := by rw [oi]; exact I.listedA i
    have fix (y : Choice n) (fy : y o.i = I.a i) : y i = I.a i :=
      (congrArg y oi.symm).trans fy
    exact fixedBanWithExtra I.hL o (I.a i) c ml ic
      (fun y fy ny => nq y i (fix y fy) ny) ns x lx qx
      (fun y fy ny => sep y (fix y fy) ny)

private structure Alternative {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) where
  row : Fin 3
  color : Fin n
  inList : color ∈ L (.left row)
  changes : color ≠ I.a row
  score : Qualifies (changeAt I.a row color) D r

private def AlternateChoice {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} {I : Instance L D r} (x : Alternative I) : Choice n :=
  changeAt I.a x.row x.color

private theorem altMissing {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} {I : Instance L D r}
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j) (x : Alternative I) :
    ¬ Uses (AlternateChoice x) (I.a x.row) :=
  changeAvoid x.changes (fun j hn => adistinct j x.row hn)

private theorem altKeys {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} {I : Instance L D r}
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (x y : Alternative I) (eq : Same (AlternateChoice x) (AlternateChoice y)) :
    x.row = y.row ∧ x.color = y.color := by
  have rows : x.row = y.row := by
    by_cases h : x.row = y.row
    · exact h
    · have uses : Uses (AlternateChoice y) (I.a x.row) :=
        ⟨x.row,unchanged I.a y.color h⟩
      exact (altMissing adistinct x ((eq _).mpr uses)).elim
  have usedX : Uses (AlternateChoice x) x.color := ⟨x.row,changed I.a _ _⟩
  obtain ⟨t,ht⟩ := (eq x.color).mp usedX
  refine ⟨rows, ?_⟩
  by_cases ty : t = y.row
  · subst t
    exact ht.symm.trans (changed I.a y.row y.color)
  · have tx : t ≠ x.row := fun h => ty (h.trans rows)
    have old : I.a t = x.color := (unchanged I.a y.color ty).symm.trans ht
    have sameChoice : AlternateChoice x t = AlternateChoice x x.row :=
      (unchanged I.a x.color tx).trans (old.trans (changed I.a x.row x.color).symm)
    exact (noShort _ (changeListed I.listedA x.inList) x.score
      (collision _ t x.row tx sameChoice)).elim

private theorem all4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  refine Fin.cases c (fun l => ?_) k
  exact Fin.cases d (fun z => Fin.elim0 z) l

private def tab4 {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

private theorem packAlternatives {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (extra : Choice n) (le : ListedLeft L extra) (qe : Qualifies extra D r)
    (alts : Fin 4 → Alternative I)
    (keys : ∀ i j, (alts i).row = (alts j).row → (alts i).color = (alts j).color → i = j)
    (baseApart : ∀ j, ¬ Same extra (AlternateChoice (alts j))) :
    Certificate L D r := by
  let xs : Fin 5 → Choice n := Fin.cases extra (fun i => AlternateChoice (alts i))
  have listed : ∀ i, ListedLeft L (xs i) := by
    intro i
    refine Fin.cases le (fun j => ?_) i
    exact changeListed I.listedA (alts j).inList
  have score : ∀ i, Qualifies (xs i) D r := by
    intro i
    refine Fin.cases qe (fun j => ?_) i
    exact (alts j).score
  refine Or.inr ⟨xs, ?_,listed,score⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro k
    refine Fin.cases (fun _ => rfl) (fun l => ?_) k
    intro same
    exact (baseApart l same).elim
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · intro same
      exact (baseApart j (fun c => (same c).symm)).elim
    · intro same
      obtain ⟨row,color⟩ := altKeys adistinct noShort (alts j) (alts l) same
      exact congrArg Fin.succ (keys j l row color)

private theorem fourKeys {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} {I : Instance L D r} (a b c d : Alternative I)
    (ab : a.row = b.row → a.color ≠ b.color)
    (ac : a.row = c.row → a.color ≠ c.color)
    (ad : a.row = d.row → a.color ≠ d.color)
    (bc : b.row = c.row → b.color ≠ c.color)
    (bd : b.row = d.row → b.color ≠ d.color)
    (cd : c.row = d.row → c.color ≠ d.color) :
    ∀ p q, (tab4 a b c d p).row = (tab4 a b c d q).row →
      (tab4 a b c d p).color = (tab4 a b c d q).color → p = q := by
  refine all4 ?_ ?_ ?_ ?_
  all_goals refine all4 ?_ ?_ ?_ ?_
  all_goals
    intro row color
    first
    | rfl
    | exact (ab row color).elim
    | exact (ab row.symm color.symm).elim
    | exact (ac row color).elim
    | exact (ac row.symm color.symm).elim
    | exact (ad row color).elim
    | exact (ad row.symm color.symm).elim
    | exact (bc row color).elim
    | exact (bc row.symm color.symm).elim
    | exact (bd row color).elim
    | exact (bd row.symm color.symm).elim
    | exact (cd row color).elim
    | exact (cd row.symm color.symm).elim

private def c {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Fin n := I.b 0

private def d {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Fin n := I.b 2

private def Outside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (i : Fin 3) : Prop :=
  I.a i ≠ c I ∧ I.a i ≠ d I

private theorem atLeastOneOutside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j) : ∃ i, Outside I i := by
  classical
  by_cases h : ∃ i, Outside I i
  · exact h
  · have inPair (i : Fin 3) : I.a i = c I ∨ I.a i = d I := by
      by_cases hc : I.a i = c I
      · exact Or.inl hc
      · by_cases hd : I.a i = d I
        · exact Or.inr hd
        · exact (h ⟨i,hc,hd⟩).elim
    rcases inPair 0 with h0 | h0 <;> rcases inPair 1 with h1 | h1 <;>
      rcases inPair 2 with h2 | h2 <;>
      first
      | exact (adistinct 0 1 (by decide) (h0.trans h1.symm)).elim
      | exact (adistinct 0 2 (by decide) (h0.trans h2.symm)).elim
      | exact (adistinct 1 2 (by decide) (h1.trans h2.symm)).elim

private theorem scoreDoubles {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (sameC : I.b 1 = c I) (sameD : I.b 3 = d I) (x : Choice n) (i j : Fin 3)
    (ij : i ≠ j) (fi : x i = I.a i) (fj : x j = I.a j)
    (b : Fin n) (br : b = c I ∨ b = d I) (avoid : ¬ Uses x b) :
    Qualifies x D r := by
  rcases br with eq | eq
  · have p0 : ¬ Uses x (I.b 0) := by change ¬ Uses x (c I); rw [← eq]; exact avoid
    have p1 : ¬ Uses x (I.b 1) := by rw [sameC,← eq]; exact avoid
    exact scoreTwoTwo I x i j ij fi fj 0 1 (by decide) p0 p1
  · have p2 : ¬ Uses x (I.b 2) := by change ¬ Uses x (d I); rw [← eq]; exact avoid
    have p3 : ¬ Uses x (I.b 3) := by rw [sameD,← eq]; exact avoid
    exact scoreTwoTwo I x i j ij fi fj 2 3 (by decide) p2 p3

private theorem changeDouble {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (sameC : I.b 1 = c I) (sameD : I.b 3 = d I)
    (i : Fin 3) (u b : Fin n) (br : b = c I ∨ b = d I) (ub : u ≠ b)
    (other : ∀ j, j ≠ i → I.a j ≠ b) : Qualifies (changeAt I.a i u) D r := by
  obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
  exact scoreDoubles I sameC sameD _ j k jk (unchanged _ _ (Ne.symm ij))
    (unchanged _ _ (Ne.symm ik)) b br (changeAvoid ub other)

private theorem outsidePair22 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (sameC : I.b 1 = c I) (sameD : I.b 3 = d I)
    (cd : c I ≠ d I)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (o : Rows) (oi : Outside I o.i) (oj : Outside I o.j) : Certificate L D r := by
  have outsideBan (t : Fin 3) (ot : Outside I t) {b : Fin n}
      (br : b = c I ∨ b = d I) : I.a t ≠ b := by
    rcases br with e | e
    · rw [e]; exact ot.1
    · rw [e]; exact ot.2
  have scoreK (u : Fin n) : Qualifies (changeAt I.a o.k u) D r := by
    have keep (b : Fin n) (br : b = c I ∨ b = d I) :
        ∀ t, t ≠ o.k → I.a t ≠ b := by
      intro t nt
      rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
      · subst t; exact outsideBan o.i oi br
      · subst t; exact outsideBan o.j oj br
      · exact (nt e).elim
    by_cases uc : u = c I
    · exact changeDouble I sameC sameD o.k u (d I) (Or.inr rfl) (fun h => cd (uc.symm.trans h))
        (keep _ (Or.inr rfl))
    · exact changeDouble I sameC sameD o.k u (c I) (Or.inl rfl) uc (keep _ (Or.inl rfl))
  have thirdBan : ∃ b, (b = c I ∨ b = d I) ∧ I.a o.k ≠ b := by
    by_cases h : I.a o.k = c I
    · exact ⟨d I,Or.inr rfl,fun e => cd (h.symm.trans e)⟩
    · exact ⟨c I,Or.inl rfl,h⟩
  obtain ⟨b,br,kb⟩ := thirdBan
  have fixI (t : Fin 3) (ti : t ≠ o.i) : I.a t ≠ b := by
    rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
    · exact (ti e).elim
    · subst t; exact outsideBan o.j oj br
    · subst t; exact kb
  have fixJ (t : Fin 3) (tj : t ≠ o.j) : I.a t ≠ b := by
    rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
    · subst t; exact outsideBan o.i oi br
    · exact (tj e).elim
    · subst t; exact kb
  obtain ⟨k0,k1,m0,m1,n0,n1,n01⟩ := avoidOne I.hL o.k (I.a o.k)
  obtain ⟨u,mu,ub,ui⟩ := avoidTwo I.hL o.i b (I.a o.i)
  obtain ⟨v,mv,vb,vj⟩ := avoidTwo I.hL o.j b (I.a o.j)
  let x0 : Alternative I := ⟨o.k,k0,m0,n0,scoreK k0⟩
  let x1 : Alternative I := ⟨o.k,k1,m1,n1,scoreK k1⟩
  let x2 : Alternative I := ⟨o.i,u,mu,ui,changeDouble I sameC sameD o.i u b br ub fixI⟩
  let x3 : Alternative I := ⟨o.j,v,mv,vj,changeDouble I sameC sameD o.j v b br vb fixJ⟩
  have baseOmit : ¬ Uses I.a b := by
    intro has
    obtain ⟨t,ht⟩ := has
    rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
    · subst t; exact outsideBan o.i oi br ht
    · subst t; exact outsideBan o.j oj br ht
    · subst t; exact kb ht
  have baseScore : Qualifies I.a D r := by
    rcases br with eq | eq
    · have miss : ¬ Uses I.a (I.b 0) := by change ¬ Uses I.a (c I); rw [← eq]; exact baseOmit
      exact scoreThreeOne I 0 miss
    · have miss : ¬ Uses I.a (I.b 2) := by change ¬ Uses I.a (d I); rw [← eq]; exact baseOmit
      exact scoreThreeOne I 2 miss
  let alts := tab4 x0 x1 x2 x3
  have sep (m : Fin 4) : ¬ Same I.a (AlternateChoice (alts m)) := by
    intro e
    exact altMissing adistinct (alts m) ((e _).mp ⟨(alts m).row,rfl⟩)
  refine packAlternatives I adistinct noShort I.a I.listedA baseScore alts ?_ sep
  exact
    (fourKeys x0 x1 x2 x3 (fun _ => n01)
      (fun e => (o.ik e.symm).elim) (fun e => (o.jk e.symm).elim)
      (fun e => (o.ik e.symm).elim) (fun e => (o.jk e.symm).elim)
      (fun e => (o.ij e).elim))

private theorem insidePair22 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (sameC : I.b 1 = c I) (sameD : I.b 3 = d I)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (o : Rows)
    (jr : I.a o.j = c I ∨ I.a o.j = d I) (kr : I.a o.k = c I ∨ I.a o.k = d I) :
    Certificate L D r := by
  have fixJ (t : Fin 3) (tj : t ≠ o.j) : I.a t ≠ I.a o.j := adistinct t o.j tj
  have fixK (t : Fin 3) (tk : t ≠ o.k) : I.a t ≠ I.a o.k := adistinct t o.k tk
  obtain ⟨j0,j1,mj0,mj1,nj0,nj1,nj⟩ := avoidOne I.hL o.j (I.a o.j)
  obtain ⟨k0,k1,mk0,mk1,nk0,nk1,nk⟩ := avoidOne I.hL o.k (I.a o.k)
  let x0 : Alternative I := ⟨o.j,j0,mj0,nj0,changeDouble I sameC sameD o.j j0 _ jr nj0 fixJ⟩
  let x1 : Alternative I := ⟨o.j,j1,mj1,nj1,changeDouble I sameC sameD o.j j1 _ jr nj1 fixJ⟩
  let x2 : Alternative I := ⟨o.k,k0,mk0,nk0,changeDouble I sameC sameD o.k k0 _ kr nk0 fixK⟩
  let x3 : Alternative I := ⟨o.k,k1,mk1,nk1,changeDouble I sameC sameD o.k k1 _ kr nk1 fixK⟩
  let alts := tab4 x0 x1 x2 x3
  obtain ⟨x,lx,nc,nd⟩ := avoidTwoEverywhere I.hL (c I) (d I)
  have n1 : ¬ Uses x (I.b 1) := by rw [sameC]; exact nc
  have n3 : ¬ Uses x (I.b 3) := by rw [sameD]; exact nd
  have all : ∀ i, ¬ Uses x (I.b i) :=
    all4 (P := fun i => ¬ Uses x (I.b i)) nc n1 nd n3
  have notJ : ¬ Uses x (I.a o.j) := by
    rcases jr with e | e
    · rw [e]; exact nc
    · rw [e]; exact nd
  have notK : ¬ Uses x (I.a o.k) := by
    rcases kr with e | e
    · rw [e]; exact nc
    · rw [e]; exact nd
  have sep : ∀ i, ¬ Same x (AlternateChoice (alts i)) := by
    refine all4 ?_ ?_ ?_ ?_
    · intro e
      exact notK ((e _).mpr ⟨o.k,unchanged I.a j0 (Ne.symm o.jk)⟩)
    · intro e
      exact notK ((e _).mpr ⟨o.k,unchanged I.a j1 (Ne.symm o.jk)⟩)
    · intro e
      exact notJ ((e _).mpr ⟨o.j,unchanged I.a k0 o.jk⟩)
    · intro e
      exact notJ ((e _).mpr ⟨o.j,unchanged I.a k1 o.jk⟩)
  refine packAlternatives I adistinct noShort x lx (scoreZeroFour I x all) alts ?_ sep
  exact fourKeys x0 x1 x2 x3 (fun _ => nj)
    (fun e => (o.jk e).elim) (fun e => (o.jk e).elim)
    (fun e => (o.jk e).elim) (fun e => (o.jk e).elim) (fun _ => nk)

/-- Pattern 22: slots (0,1) and (2,3) are the two doubles. -/
theorem twoDoubles {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (sameC : I.b 1 = c I) (sameD : I.b 3 = d I) (cd : c I ≠ d I) : Certificate L D r := by
  classical
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (y : Choice n) (ly : ListedLeft L y) (qy : Qualifies y D r) : ¬ Short y :=
      fun h => short ⟨y,ly,h,qy⟩
    have adistinct (i j : Fin 3) (ij : i ≠ j) : I.a i ≠ I.a j := by
      intro eq
      obtain ⟨k,ik,jk⟩ := thirdRow i j ij
      let o : Rows := ⟨i,j,k,ij,ik,jk⟩
      have choose : ∃ b, (b = c I ∨ b = d I) ∧ I.a i ≠ b := by
        by_cases h : I.a i = c I
        · exact ⟨d I,Or.inr rfl,fun e => cd (h.symm.trans e)⟩
        · exact ⟨c I,Or.inl rfl,h⟩
      obtain ⟨b,br,ib⟩ := choose
      obtain ⟨v,mv,vb,_⟩ := avoidTwo I.hL k b b
      let x := put o (I.a i) (I.a j) v
      have sh : Short x := collision x i j ij ((atI o _ _ _).trans (eq.trans (atJ o _ _ _).symm))
      have miss : ¬ Uses x b := putAvoid o ib (fun h => ib (eq.trans h)) vb
      exact short ⟨x,putListed o (I.listedA i) (I.listedA j) mv,sh,
        scoreDoubles I sameC sameD x i j ij (atI o _ _ _) (atJ o _ _ _) b br miss⟩
    obtain ⟨i,oi⟩ := atLeastOneOutside I adistinct
    obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
    let o : Rows := ⟨i,j,k,ij,ik,jk⟩
    have inside (t : Fin 3) (inc : ¬ Outside I t) : I.a t = c I ∨ I.a t = d I := by
      by_cases hc : I.a t = c I
      · exact Or.inl hc
      · by_cases hd : I.a t = d I
        · exact Or.inr hd
        · exact (inc ⟨hc,hd⟩).elim
    by_cases oj : Outside I j
    · exact outsidePair22 I sameC sameD cd adistinct ns o oi oj
    · by_cases ok : Outside I k
      · let flip : Rows := ⟨i,k,j,ik,ij,Ne.symm jk⟩
        exact outsidePair22 I sameC sameD cd adistinct ns flip oi ok
      · exact insidePair22 I sameC sameD adistinct ns o (inside j oj) (inside k ok)

/-- Pattern 211, repeated left request colors. Slots 0,1 form the double;
    slots 2,3 are its distinct singleton colors. -/
theorem doubleAndSinglesRepeatedLeft {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (i j : Fin 3) (ij : i ≠ j) (sameLeft : I.a i = I.a j) : Certificate L D r := by
  obtain ⟨k,ik,jk⟩ := thirdRow i j ij
  let o : Rows := ⟨i,j,k,ij,ik,jk⟩
  have pick :
      ∃ p q : Fin 4, p ≠ q ∧ I.a i ≠ I.b p ∧ I.a i ≠ I.b q := by
    by_cases h : I.a i = I.b 0
    · exact ⟨2,3,by decide,fun e => cd (h.symm.trans e),fun e => ce (h.symm.trans e)⟩
    · exact ⟨0,1,by decide,h,fun e => h (e.trans same)⟩
  obtain ⟨p,q,pq,hp,hq⟩ := pick
  obtain ⟨v,mv,vp,vq⟩ := avoidTwo I.hL k (I.b p) (I.b q)
  let x := put o (I.a i) (I.a j) v
  have nc : ¬ Uses x (I.b p) := putAvoid o hp (fun h => hp (sameLeft.trans h)) vp
  have nd : ¬ Uses x (I.b q) := putAvoid o hq (fun h => hq (sameLeft.trans h)) vq
  have sh : Short x :=
    collision x i j ij ((atI o _ _ _).trans (sameLeft.trans (atJ o _ _ _).symm))
  exact Or.inl ⟨x,putListed o (I.listedA i) (I.listedA j) mv,sh,
    scoreTwoTwo I x i j ij (atI o _ _ _) (atJ o _ _ _) p q pq nc nd⟩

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

private theorem noFourIntoThree :
    ¬ (∃ f : Fin 4 → Fin 3, ∀ i j, f i = f j → i = j) := by
  intro h
  obtain ⟨f,hf⟩ := h
  let g : Fin 5 → Fin 4 := Fin.cases 0 (fun i => (f i).succ)
  have nz (i : Fin 3) : i.succ ≠ 0 := by
    intro e
    have ev := congrArg (fun j : Fin 4 => j.val) e
    change Nat.succ i.val = 0 at ev
    exact Nat.succ_ne_zero _ ev
  refine FlexK34.LowerDependencies.noFiveIntoFour ⟨g, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro l
    refine Fin.cases (fun _ => rfl) (fun k => ?_) l
    intro eq
    exact (nz (f k) eq.symm).elim
  · intro l
    refine Fin.cases ?_ (fun k => ?_) l
    · intro eq
      exact (nz (f j) eq).elim
    · intro eq
      have ev := congrArg (fun x : Fin 4 => x.val) eq
      change Nat.succ (f j).val = Nat.succ (f k).val at ev
      exact congrArg Fin.succ (hf j k (Fin.ext (Nat.succ.inj ev)))

/-- The four right requests in pattern 1111 have pairwise distinct colors. -/
def DistinctRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Prop :=
  ∀ p q, I.b p = I.b q → p = q

private theorem someRightFree {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I) (x : Choice n) :
    ∃ p, ¬ Uses x (I.b p) := by
  classical
  by_cases found : ∃ p, ¬ Uses x (I.b p)
  · exact found
  · have uses (p : Fin 4) : Uses x (I.b p) := by
      by_cases hu : Uses x (I.b p)
      · exact hu
      · exact (found ⟨p,hu⟩).elim
    let f (p : Fin 4) : Fin 3 := Classical.choose (uses p)
    have fx (p : Fin 4) : x (f p) = I.b p := Classical.choose_spec (uses p)
    apply False.elim
    refine noFourIntoThree ⟨f, ?_⟩
    intro p q e
    exact diff p q ((fx p).symm.trans ((congrArg x e).trans (fx q)))

private theorem twoRightFree {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I)
    (x : Choice n) (u v : Fin n)
    (cap : ∀ p, Uses x (I.b p) → I.b p = u ∨ I.b p = v) :
    ∃ p q, p ≠ q ∧ ¬ Uses x (I.b p) ∧ ¬ Uses x (I.b q) := by
  apply twoMisses (fun p => Uses x (I.b p))
  intro i j k ij ik jk hi hj hk
  exact noThreeInTwo (fun e => ij (diff i j e)) (fun e => ik (diff i k e))
    (fun e => jk (diff j k e)) (cap i hi) (cap j hj) (cap k hk)

/-- Pattern 1111 outside arm: some left request color is outside the four right colors. -/
theorem distinctRightOutside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I)
    (i : Fin 3) (out : ∀ p : Fin 4, I.a i ≠ I.b p) : Certificate L D r := by
  classical
  obtain ⟨p,miss⟩ := someRightFree I diff I.a
  have base : Qualifies I.a D r := scoreThreeOne I p miss
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (y : Choice n) (ly : ListedLeft L y) (qy : Qualifies y D r) : ¬ Short y :=
      fun h => short ⟨y,ly,h,qy⟩
    have adistinct (s t : Fin 3) (st : s ≠ t) : I.a s ≠ I.a t :=
      fun h => ns I.a I.listedA base (collision I.a s t st h)
    obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
    have qJ (v : Fin n) : Qualifies (changeAt I.a j v) D r := by
      let x := changeAt I.a j v
      have cap (p : Fin 4) (hi : Uses x (I.b p)) : I.b p = v ∨ I.b p = I.a k := by
        obtain ⟨t,ht⟩ := hi
        rcases coverRows i j k t ij ik jk with e | e | e
        · subst t
          exact (out p ((unchanged I.a v ij).symm.trans ht)).elim
        · subst t
          exact Or.inl (ht.symm.trans (changed I.a j v))
        · subst t
          exact Or.inr (ht.symm.trans (unchanged I.a v (Ne.symm jk)))
      obtain ⟨p,q,pq,mp,mq⟩ := twoRightFree I diff x v (I.a k) cap
      exact scoreTwoTwo I x i k ik (unchanged I.a v ij)
        (unchanged I.a v (Ne.symm jk)) p q pq mp mq
    have qK (v : Fin n) : Qualifies (changeAt I.a k v) D r := by
      let x := changeAt I.a k v
      have cap (p : Fin 4) (hi : Uses x (I.b p)) : I.b p = v ∨ I.b p = I.a j := by
        obtain ⟨t,ht⟩ := hi
        rcases coverRows i j k t ij ik jk with e | e | e
        · subst t
          exact (out p ((unchanged I.a v ik).symm.trans ht)).elim
        · subst t
          exact Or.inr (ht.symm.trans (unchanged I.a v jk))
        · subst t
          exact Or.inl (ht.symm.trans (changed I.a k v))
      obtain ⟨p,q,pq,mp,mq⟩ := twoRightFree I diff x v (I.a j) cap
      exact scoreTwoTwo I x i j ij (unchanged I.a v ik) (unchanged I.a v jk) p q pq mp mq
    obtain ⟨j0,j1,mj0,mj1,nj0,nj1,nj⟩ := avoidOne I.hL j (I.a j)
    obtain ⟨k0,k1,mk0,mk1,nk0,nk1,nk⟩ := avoidOne I.hL k (I.a k)
    let x0 : Alternative I := ⟨j,j0,mj0,nj0,qJ j0⟩
    let x1 : Alternative I := ⟨j,j1,mj1,nj1,qJ j1⟩
    let x2 : Alternative I := ⟨k,k0,mk0,nk0,qK k0⟩
    let x3 : Alternative I := ⟨k,k1,mk1,nk1,qK k1⟩
    let alts := tab4 x0 x1 x2 x3
    have sep (m : Fin 4) : ¬ Same I.a (AlternateChoice (alts m)) := by
      intro e
      exact altMissing adistinct (alts m) ((e _).mp ⟨(alts m).row,rfl⟩)
    refine packAlternatives I adistinct ns I.a I.listedA base alts ?_ sep
    exact fourKeys x0 x1 x2 x3 (fun _ => nj)
      (fun e => (jk e).elim) (fun e => (jk e).elim)
      (fun e => (jk e).elim) (fun e => (jk e).elim) (fun _ => nk)

/-- Score any single change in 211 when neither the left requests nor its
    replacement use the double. This is the input to the still-open count. -/
theorem doubleAndSinglesChangeAvoidingDouble {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (noDouble : ∀ i, I.a i ≠ I.b 0)
    (i : Fin 3) (v : Fin n) (vc : v ≠ I.b 0) :
    Qualifies (changeAt I.a i v) D r := by
  obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
  have miss : ¬ Uses (changeAt I.a i v) (I.b 0) :=
    changeAvoid vc (fun j _ => noDouble j)
  have miss1 : ¬ Uses (changeAt I.a i v) (I.b 1) := by rw [same]; exact miss
  exact scoreTwoTwo I _ j k jk (unchanged I.a v (Ne.symm ij))
    (unchanged I.a v (Ne.symm ik)) 0 1 (by decide) miss miss1

end FlexK34.Seven
