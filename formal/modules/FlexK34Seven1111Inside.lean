import FlexK34Seven

/-! Private, unchecked final named seven-request case. -/
namespace FlexK34.Seven1111Inside

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall
open FlexK34.Seven (Instance DistinctRight)

private theorem leftNe {i j : Fin 3} (h : i ≠ j) : Vertex.left i ≠ Vertex.left j := by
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

private theorem scoreThreeOne {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (p : Fin 4)
    (miss : ¬ Uses I.a (I.b p)) : Qualifies I.a D r :=
  fourMatches I.len (.left 0) (.left 1) (.left 2) (.right (I.rightIndex p))
    (leftNe (by decide)) (leftNe (by decide)) (leftRightNe 0 _)
    (leftNe (by decide)) (leftRightNe 1 _) (leftRightNe 2 _)
    (I.leftMem 0) (I.leftMem 1) (I.leftMem 2) (I.rightMem p) rfl rfl rfl miss

private theorem all4 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  refine Fin.cases c (fun l => ?_) k
  exact Fin.cases d (fun z => Fin.elim0 z) l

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
  refine FlexK34.LowerDependencies.noFiveIntoFour ⟨pick, ?_⟩
  intro i j h
  apply sep i j
  exact (spec i).symm.trans ((congrArg r h).trans (spec j))

private structure Good {n : Nat} (L : ListAssignment (Fin n)) (D : List Vertex)
    (r : Request (Fin n) D) where
  x : Choice n
  listed : ListedLeft L x
  score : Qualifies x D r

private theorem five {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (a b c d e : Good L D r)
    (ab : ¬ Same a.x b.x) (ac : ¬ Same a.x c.x) (ad : ¬ Same a.x d.x) (ae : ¬ Same a.x e.x)
    (bc : ¬ Same b.x c.x) (bd : ¬ Same b.x d.x) (be : ¬ Same b.x e.x)
    (cd : ¬ Same c.x d.x) (ce : ¬ Same c.x e.x) (de : ¬ Same d.x e.x) :
    Certificate L D r := by
  let f := table5 a b c d e
  refine Or.inr ⟨fun i => (f i).x, ?_,fun i => (f i).listed,fun i => (f i).score⟩
  change ∀ i j, Same (f i).x (f j).x → i = j
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals
    intro h
    first
    | rfl
    | exact (ab h).elim
    | exact (ab (fun t => (h t).symm)).elim
    | exact (ac h).elim
    | exact (ac (fun t => (h t).symm)).elim
    | exact (ad h).elim
    | exact (ad (fun t => (h t).symm)).elim
    | exact (ae h).elim
    | exact (ae (fun t => (h t).symm)).elim
    | exact (bc h).elim
    | exact (bc (fun t => (h t).symm)).elim
    | exact (bd h).elim
    | exact (bd (fun t => (h t).symm)).elim
    | exact (be h).elim
    | exact (be (fun t => (h t).symm)).elim
    | exact (cd h).elim
    | exact (cd (fun t => (h t).symm)).elim
    | exact (ce h).elim
    | exact (ce (fun t => (h t).symm)).elim
    | exact (de h).elim
    | exact (de (fun t => (h t).symm)).elim


private def InRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (v : Fin n) : Prop :=
  ∃ p : Fin 4, I.b p = v

-- The changed entry may be outside the right palette, or repeat a kept color.
-- In either event the two kept left requests and two right requests count.
private theorem scoreChange {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I)
    (i : Fin 3) (z : Fin n)
    (allowed : ∀ p : Fin 4, z = I.b p → ∃ j, j ≠ i ∧ I.a j = z) :
    Qualifies (changeAt I.a i z) D r := by
  obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
  let x := changeAt I.a i z
  have cap (p : Fin 4) (hu : Uses x (I.b p)) : I.b p = I.a j ∨ I.b p = I.a k := by
    obtain ⟨t,ht⟩ := hu
    by_cases ti : t = i
    · subst t
      have zp : z = I.b p := (changed I.a i z).symm.trans ht
      obtain ⟨l,li,hl⟩ := allowed p zp
      rcases coverRows i j k l ij ik jk with h | h | h
      · exact (li h).elim
      · subst l
        exact Or.inl ((hl.trans zp).symm)
      · subst l
        exact Or.inr ((hl.trans zp).symm)
    · have h := (unchanged I.a z ti).symm.trans ht
      rcases coverRows i j k t ij ik jk with e | e | e
      · exact (ti e).elim
      · subst t; exact Or.inl h.symm
      · subst t; exact Or.inr h.symm
  obtain ⟨p,q,pq,freeP,freeQ⟩ := twoRightFree I diff x (I.a j) (I.a k) cap
  exact scoreTwoTwo I x j k jk (unchanged I.a z (Ne.symm ij))
    (unchanged I.a z (Ne.symm ik)) p q pq freeP freeQ

private theorem otherThreeRight : ∀ p : Fin 4,
    ∃ i j k : Fin 4, i ≠ p ∧ j ≠ p ∧ k ≠ p ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine all4 ?_ ?_ ?_ ?_
  · exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩

-- Where the two changed entries are outside, the only right color the
-- palette can use is the color requested by the remaining left vertex.
private theorem scoreDoubleChange {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I) (o : Rows)
    (u v : Fin n) (ou : ¬ InRight I u) (ov : ¬ InRight I v) (inside : InRight I (I.a o.k)) :
    Qualifies (put o u v (I.a o.k)) D r := by
  obtain ⟨p,hp⟩ := inside
  obtain ⟨i,j,k,ip,jp,kp,ij,ik,jk⟩ := otherThreeRight p
  let x := put o u v (I.a o.k)
  have free (q : Fin 4) (qp : q ≠ p) : ¬ Uses x (I.b q) :=
    putAvoid o (fun h => ou ⟨q,h.symm⟩) (fun h => ov ⟨q,h.symm⟩)
      (fun e => qp (diff q p (e.symm.trans hp.symm)))
  exact scoreOneThree I x o.k (atK o _ _ _) i j k ij ik jk (free i ip) (free j jp) (free k kp)

/-- The (3,4)/1111 arm in which every left request color occurs on the right.
Each pattern hypothesis is on the original request; no list is replaced. -/
theorem distinctRightAllInside {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r) (diff : DistinctRight I)
    (inside : ∀ i : Fin 3, ∃ p : Fin 4, I.b p = I.a i) : Certificate L D r := by
  classical
  obtain ⟨p,mp⟩ := someRightFree I diff I.a
  have baseScore : Qualifies I.a D r := scoreThreeOne I p mp
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ad (i j : Fin 3) (ij : i ≠ j) : I.a i ≠ I.a j :=
      fun h => short ⟨I.a,I.listedA,collision I.a i j ij h,baseScore⟩
    have noOther (i j : Fin 3) (ij : i ≠ j) (m : I.a j ∈ L (.left i)) : False := by
      let x := changeAt I.a i (I.a j)
      have q : Qualifies x D r :=
        scoreChange I diff i (I.a j) (fun _ _ => ⟨j,Ne.symm ij,rfl⟩)
      have same : x i = x j :=
        (changed I.a i (I.a j)).trans (unchanged I.a (I.a j) (Ne.symm ij)).symm
      exact short ⟨x,changeListed I.listedA m,collision x i j ij same,q⟩
    have supplies (i : Fin 3) : ∃ z, z ∈ L (.left i) ∧ ¬ InRight I z := by
      obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
      obtain ⟨u,v,mu,mv,ui,vi,uv⟩ := avoidOne I.hL i (I.a i)
      by_cases ru : InRight I u
      · by_cases rv : InRight I v
        · have uj : u ≠ I.a j := by
            intro e
            apply noOther i j ij
            rw [← e]
            exact mu
          have uk : u ≠ I.a k := by
            intro e
            apply noOther i k ik
            rw [← e]
            exact mu
          have vj : v ≠ I.a j := by
            intro e
            apply noOther i j ij
            rw [← e]
            exact mv
          have vk : v ≠ I.a k := by
            intro e
            apply noOther i k ik
            rw [← e]
            exact mv
          let fiveColors : Fin 5 → Fin n := table5 (I.a i) (I.a j) (I.a k) u v
          have inj : ∀ p q, fiveColors p = fiveColors q → p = q :=
            table5Injective (ad i j ij) (ad i k ik) (Ne.symm ui) (Ne.symm vi)
              (ad j k jk) (Ne.symm uj) (Ne.symm vj) (Ne.symm uk) (Ne.symm vk) uv
          have all : ∀ p, InRight I (fiveColors p) :=
            all5 (P := fun p => InRight I (fiveColors p)) (inside i) (inside j) (inside k) ru rv
          exact (neverFiveRight I.b fiveColors inj all).elim
        · exact ⟨v,mv,rv⟩
      · exact ⟨u,mu,ru⟩
    let z : Choice n := fun i => Classical.choose (supplies i)
    have hz (i : Fin 3) : z i ∈ L (.left i) ∧ ¬ InRight I (z i) :=
      Classical.choose_spec (supplies i)
    have allOutside (i j : Fin 3) : z i ≠ I.a j := by
      intro h
      obtain ⟨p,hp⟩ := inside j
      exact (hz i).2 ⟨p,hp.trans h.symm⟩
    let y (i : Fin 3) := changeAt I.a i (z i)
    let yGood (i : Fin 3) : Good L D r :=
      ⟨y i,changeListed I.listedA (hz i).1,
        scoreChange I diff i (z i) (fun p eq => ((hz i).2 ⟨p,eq.symm⟩).elim)⟩
    have yMiss (i : Fin 3) : ¬ Uses (y i) (I.a i) :=
      changeAvoid (allOutside i i) (fun j e => ad j i e)
    have baseApart (i : Fin 3) : ¬ Same I.a (y i) :=
      fun eq => yMiss i ((eq _).mp ⟨i,rfl⟩)
    have singlesApart (i j : Fin 3) (ij : i ≠ j) : ¬ Same (y i) (y j) :=
      fun eq => yMiss i ((eq _).mpr ⟨i,unchanged I.a (z j) ij⟩)
    let o : Rows := ⟨0,1,2,by decide,by decide,by decide⟩
    let x := put o (z 0) (z 1) (I.a 2)
    have xListed : ListedLeft L x := putListed o (hz 0).1 (hz 1).1 (I.listedA 2)
    have xScore : Qualifies x D r :=
      scoreDoubleChange I diff o (z 0) (z 1) (hz 0).2 (hz 1).2 (inside 2)
    have xMiss0 : ¬ Uses x (I.a 0) :=
      putAvoid o (allOutside 0 0) (allOutside 1 0) (ad 2 0 (by decide))
    have xMiss1 : ¬ Uses x (I.a 1) :=
      putAvoid o (allOutside 0 1) (allOutside 1 1) (ad 2 1 (by decide))
    have finalApart (i : Fin 3) : ¬ Same (y i) x := by
      intro eq
      by_cases h : (0 : Fin 3) = i
      · have ne : (1 : Fin 3) ≠ i := fun e => (by decide : (0 : Fin 3) ≠ 1) (h.trans e.symm)
        exact xMiss1 ((eq _).mp ⟨1,unchanged I.a (z i) ne⟩)
      · exact xMiss0 ((eq _).mp ⟨0,unchanged I.a (z i) h⟩)
    exact five ⟨I.a,I.listedA,baseScore⟩ (yGood 0) (yGood 1) (yGood 2)
      ⟨x,xListed,xScore⟩
      (baseApart 0) (baseApart 1) (baseApart 2) (fun eq => xMiss0 ((eq _).mp ⟨0,rfl⟩))
      (singlesApart 0 1 (by decide)) (singlesApart 0 2 (by decide)) (finalApart 0)
      (singlesApart 1 2 (by decide)) (finalApart 1) (finalApart 2)

end FlexK34.Seven1111Inside
