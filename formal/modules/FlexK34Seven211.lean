import FlexK34Seven

/-! Private, unchecked total-seven 211 candidates. -/
namespace FlexK34.Seven211

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall
open FlexK34.Seven (Instance doubleAndSinglesChangeAvoidingDouble)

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

-- A retained request can be protected by picking two changed rows that miss
-- the same singleton. Replacements are outside the original request colors.
private theorem choosePair {n : Nat} (a u : Choice n) (d e : Fin n) (de : d ≠ e)
    (ad : ∀ i j, i ≠ j → a i ≠ a j) (outside : ∀ i j, u i ≠ a j) :
    ∃ o : Rows, ∃ b, (b = d ∨ b = e) ∧ u o.i ≠ b ∧ u o.j ≠ b ∧ a o.k ≠ b := by
  classical
  have present (b : Fin n) (br : b = d ∨ b = e) (t : Fin 3) (bt : a t = b) :
      ∃ o : Rows, ∃ z, (z = d ∨ z = e) ∧ u o.i ≠ z ∧ u o.j ≠ z ∧ a o.k ≠ z := by
    obtain ⟨j,k,tj,tk,jk⟩ := otherRows t
    exact ⟨⟨t,j,k,tj,tk,jk⟩,b,br,
      fun h => outside t t (h.trans bt.symm),
      fun h => outside j t (h.trans bt.symm),
      fun h => ad k t (Ne.symm tk) (h.trans bt.symm)⟩
  by_cases hd : ∃ i, a i = d
  · obtain ⟨t,ht⟩ := hd
    exact present d (Or.inl rfl) t ht
  · by_cases he : ∃ i, a i = e
    · obtain ⟨t,ht⟩ := he
      exact present e (Or.inr rfl) t ht
    · have nd (i : Fin 3) : a i ≠ d := fun h => hd ⟨i,h⟩
      have ne (i : Fin 3) : a i ≠ e := fun h => he ⟨i,h⟩
      have other (i : Fin 3) (h : u i = d) : u i ≠ e := fun he => de (h.symm.trans he)
      let r01 : Rows := ⟨0,1,2,by decide,by decide,by decide⟩
      let r02 : Rows := ⟨0,2,1,by decide,by decide,by decide⟩
      let r12 : Rows := ⟨1,2,0,by decide,by decide,by decide⟩
      by_cases h0 : u 0 = d <;> by_cases h1 : u 1 = d <;> by_cases h2 : u 2 = d <;>
        first
        | exact ⟨r01,d,Or.inl rfl,h0,h1,nd 2⟩
        | exact ⟨r02,d,Or.inl rfl,h0,h2,nd 1⟩
        | exact ⟨r12,d,Or.inl rfl,h1,h2,nd 0⟩
        | exact ⟨r01,e,Or.inr rfl,other 0 h0,other 1 h1,ne 2⟩
        | exact ⟨r02,e,Or.inr rfl,other 0 h0,other 2 h2,ne 1⟩
        | exact ⟨r12,e,Or.inr rfl,other 1 h1,other 2 h2,ne 0⟩

private theorem scoreDoubleAndSingle {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (same : I.b 1 = I.b 0)
    (x : Choice n) (i : Fin 3) (fix : x i = I.a i)
    (miss : ¬ Uses x (I.b 0)) (b : Fin n) (br : b = I.b 2 ∨ b = I.b 3)
    (mb : ¬ Uses x b) : Qualifies x D r := by
  have m1 : ¬ Uses x (I.b 1) := by rw [same]; exact miss
  rcases br with eq | eq
  · have m2 : ¬ Uses x (I.b 2) := by rw [← eq]; exact mb
    exact scoreOneThree I x i fix 0 1 2 (by decide) (by decide) (by decide) miss m1 m2
  · have m3 : ¬ Uses x (I.b 3) := by rw [← eq]; exact mb
    exact scoreOneThree I x i fix 0 1 3 (by decide) (by decide) (by decide) miss m1 m3

private theorem scoreChanged {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (same : I.b 1 = I.b 0)
    (noDouble : ∀ i, I.a i ≠ I.b 0) (i : Fin 3) (v : Fin n) (vc : v ≠ I.b 0) :
    Qualifies (changeAt I.a i v) D r := by
  exact doubleAndSinglesChangeAvoidingDouble I same noDouble i v vc

private structure Good {n : Nat} (L : ListAssignment (Fin n)) (D : List Vertex)
    (r : Request (Fin n) D) where
  x : Choice n
  listed : ListedLeft L x
  score : Qualifies x D r

private def table5 {α : Type} (a b c d e : α) : Fin 5 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0))))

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

private theorem replaceWithSelf {n : Nat} (a : Choice n) (i : Fin 3) :
    changeAt a i (a i) = a := by
  funext j
  by_cases h : j = i
  · subst j; exact changed a i (a i)
  · exact unchanged a (a i) h

/-- Full distinct-left 211 arm when the double is not a left request. -/
theorem doubleAbsent {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (de : I.b 2 ≠ I.b 3)
    (ad : ∀ i j, i ≠ j → I.a i ≠ I.a j) (noDouble : ∀ i, I.a i ≠ I.b 0) :
    Certificate L D r := by
  classical
  let c := I.b 0
  have qb : Qualifies I.a D r := by
    have h := scoreChanged I same noDouble 0 (I.a 0) (noDouble 0)
    rw [replaceWithSelf] at h
    exact h
  have supplies (i : Fin 3) : ∃ u, u ∈ L (.left i) ∧ u ≠ c ∧ u ≠ I.a i :=
    avoidTwo I.hL i c (I.a i)
  let u : Choice n := fun i => Classical.choose (supplies i)
  have hu (i : Fin 3) : u i ∈ L (.left i) ∧ u i ≠ c ∧ u i ≠ I.a i :=
    Classical.choose_spec (supplies i)
  let alt (i : Fin 3) : Alternative I :=
    ⟨i,u i,(hu i).1,(hu i).2.2,scoreChanged I same noDouble i (u i) (hu i).2.1⟩
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (y : Choice n) (ly : ListedLeft L y) (qy : Qualifies y D r) : ¬ Short y :=
      fun h => short ⟨y,ly,h,qy⟩
    have baseApart (z : Alternative I) : ¬ Same I.a (AlternateChoice z) := by
      intro eq
      exact altMissing ad z ((eq (I.a z.row)).mp ⟨z.row,rfl⟩)
    by_cases absent : ∃ i : Fin 3, c ∉ L (.left i)
    · obtain ⟨i,mc⟩ := absent
      obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
      obtain ⟨v,mv,va,vu⟩ := avoidTwo I.hL i (I.a i) (u i)
      have vc : v ≠ c := by
        intro he
        apply mc
        rw [← he]
        exact mv
      let extra : Alternative I := ⟨i,v,mv,va,scoreChanged I same noDouble i v vc⟩
      let alts := tab4 (alt i) extra (alt j) (alt k)
      refine packAlternatives I ad ns I.a I.listedA qb alts ?_ (fun t => baseApart (alts t))
      exact fourKeys (alt i) extra (alt j) (alt k) (fun _ => Ne.symm vu)
        (fun e => (ij e).elim) (fun e => (ik e).elim)
        (fun e => (ij e).elim) (fun e => (ik e).elim) (fun e => (jk e).elim)
    · have outside (i j : Fin 3) : u i ≠ I.a j := by
        intro h
        by_cases e : i = j
        · subst j
          exact (hu i).2.2 h
        · let x := AlternateChoice (alt i)
          have he : x i = x j :=
            (changed I.a i (u i)).trans (h.trans (unchanged I.a (u i) (Ne.symm e)).symm)
          exact ns x (changeListed I.listedA (hu i).1) (alt i).score (collision x i j e he)
      obtain ⟨o,b,br,ib,jb,kb⟩ := choosePair I.a u (I.b 2) (I.b 3) de ad outside
      let x := put o (u o.i) (u o.j) (I.a o.k)
      have lx : ListedLeft L x := putListed o (hu o.i).1 (hu o.j).1 (I.listedA o.k)
      have qx : Qualifies x D r :=
        scoreDoubleAndSingle I same x o.k (atK o _ _ _)
          (putAvoid o (hu o.i).2.1 (hu o.j).2.1 (noDouble o.k)) b br (putAvoid o ib jb kb)
      have noI : ¬ Uses x (I.a o.i) :=
        putAvoid o (outside o.i o.i) (outside o.j o.i) (ad o.k o.i (Ne.symm o.ik))
      have noJ : ¬ Uses x (I.a o.j) :=
        putAvoid o (outside o.i o.j) (outside o.j o.j) (ad o.k o.j (Ne.symm o.jk))
      have baseExtra : ¬ Same I.a x := fun eq => noI ((eq _).mp ⟨o.i,rfl⟩)
      have extraApart (t : Fin 3) : ¬ Same (AlternateChoice (alt t)) x := by
        intro eq
        by_cases h : o.i = t
        · have nj : o.j ≠ t := fun e => o.ij (h.trans e.symm)
          exact noJ ((eq _).mp ⟨o.j,unchanged I.a (u t) nj⟩)
        · exact noI ((eq _).mp ⟨o.i,unchanged I.a (u t) h⟩)
      have diff (i j : Fin 3) (ne : i ≠ j) :
          ¬ Same (AlternateChoice (alt i)) (AlternateChoice (alt j)) :=
        fun eq => ne (altKeys ad ns (alt i) (alt j) eq).1
      exact five ⟨I.a,I.listedA,qb⟩
        ⟨_,changeListed I.listedA (hu 0).1,(alt 0).score⟩
        ⟨_,changeListed I.listedA (hu 1).1,(alt 1).score⟩
        ⟨_,changeListed I.listedA (hu 2).1,(alt 2).score⟩ ⟨x,lx,qx⟩
        (baseApart (alt 0)) (baseApart (alt 1)) (baseApart (alt 2)) baseExtra
        (diff 0 1 (by decide)) (diff 0 2 (by decide)) (extraApart 0)
        (diff 1 2 (by decide)) (extraApart 1) (extraApart 2)

private theorem detected {n : Nat} {x y : Choice n} (c : Fin n)
    (ux : Uses x c) (ny : ¬ Uses y c) : ¬ Same x y :=
  fun eq => ny ((eq c).mp ux)

private theorem tailDistinct {n : Nat} (o : Rows) (a b v w : Fin n)
    (ns : ¬ Short (put o a b v)) (vw : v ≠ w) :
    ¬ Same (put o a b v) (put o a b w) := by
  intro eq
  have inX : Uses (put o a b v) v := ⟨o.k,atK o _ _ _⟩
  rcases putUses o ((eq v).mp inX) with h | h | h
  · exact ns (collision _ o.i o.k o.ik ((atI o _ _ _).trans (h.symm.trans (atK o _ _ _).symm)))
  · exact ns (collision _ o.j o.k o.jk ((atJ o _ _ _).trans (h.symm.trans (atK o _ _ _).symm)))
  · exact vw h

private theorem bothLeftFreeDouble {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (o : Rows) (same : I.b 1 = I.b 0)
    (v : Fin n) (ac : I.a o.i ≠ I.b 0) (bc : I.a o.j ≠ I.b 0) (vc : v ≠ I.b 0) :
    Qualifies (put o (I.a o.i) (I.a o.j) v) D r := by
  let x := put o (I.a o.i) (I.a o.j) v
  have m0 : ¬ Uses x (I.b 0) := putAvoid o ac bc vc
  have m1 : ¬ Uses x (I.b 1) := by rw [same]; exact m0
  exact scoreTwoTwo I x o.i o.j o.ij (atI o _ _ _) (atJ o _ _ _) 0 1 (by decide) m0 m1

private theorem finishingEitherSingleton {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r) (u : Fin n)
    (de : I.b 2 ≠ I.b 3) : ∃ b, (b = I.b 2 ∨ b = I.b 3) ∧ u ≠ b := by
  by_cases h : u = I.b 2
  · exact ⟨I.b 3,Or.inr rfl,fun e => de (h.symm.trans e)⟩
  · exact ⟨I.b 2,Or.inl rfl,h⟩

private theorem presentNeitherLight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (o : Rows)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (de : I.b 2 ≠ I.b 3) (kc : I.a o.k = I.b 0)
    (ab : I.a o.i ≠ I.a o.j) (ac : I.a o.i ≠ I.b 0) (bc : I.a o.j ≠ I.b 0)
    (a2 : I.a o.i ≠ I.b 2) (a3 : I.a o.i ≠ I.b 3)
    (b2 : I.a o.j ≠ I.b 2) (b3 : I.a o.j ≠ I.b 3)
    (noA : ∀ t, t ∈ L (.left o.k) → t ≠ I.a o.i)
    (noB : ∀ t, t ∈ L (.left o.k) → t ≠ I.a o.j)
    (ns : ∀ x, ListedLeft L x → Qualifies x D r → ¬ Short x) :
    Certificate L D r := by
  let a := I.a o.i
  let b := I.a o.j
  let c := I.b 0
  obtain ⟨v,w,mv,mw,vc,wc,vw⟩ := avoidOne I.hL o.k c
  have ma : a ∈ L (.left o.i) := I.listedA o.i
  have mb : b ∈ L (.left o.j) := I.listedA o.j
  have mc : c ∈ L (.left o.k) := Eq.mp (congrArg (fun z : Fin n => z ∈ L (.left o.k)) kc) (I.listedA o.k)
  let x0 : Good L D r := ⟨put o a b v,putListed o ma mb mv,
    bothLeftFreeDouble I o same v ac bc vc⟩
  let x1 : Good L D r := ⟨put o a b w,putListed o ma mb mw,
    bothLeftFreeDouble I o same w ac bc wc⟩
  let x2 : Good L D r := ⟨put o a b c,putListed o ma mb mc,
    scoreTwoTwo I _ o.i o.j o.ij (atI o _ _ _) (atJ o _ _ _) 2 3 (by decide)
      (putAvoid o a2 b2 cd) (putAvoid o a3 b3 ce)⟩
  obtain ⟨u,mu,uc,ub⟩ := avoidTwo I.hL o.j c b
  obtain ⟨p,pr,up⟩ := finishingEitherSingleton I u de
  obtain ⟨z,mz,zc,zp⟩ := avoidTwo I.hL o.k c p
  have ap : a ≠ p := by
    rcases pr with hp | hp
    · rw [hp]; exact a2
    · rw [hp]; exact a3
  let x3 : Good L D r := ⟨put o a u z,putListed o ma mu mz,
    scoreDoubleAndSingle I same _ o.i (atI o _ _ _) (putAvoid o ac uc zc)
      p pr (putAvoid o ap up zp)⟩
  obtain ⟨u',mu',u'c,u'a⟩ := avoidTwo I.hL o.i c a
  obtain ⟨p',pr',up'⟩ := finishingEitherSingleton I u' de
  obtain ⟨z',mz',zc',zp'⟩ := avoidTwo I.hL o.k c p'
  have bp : b ≠ p' := by
    rcases pr' with hp | hp
    · rw [hp]; exact b2
    · rw [hp]; exact b3
  let x4 : Good L D r := ⟨put o u' b z',putListed o mu' mb mz',
    scoreDoubleAndSingle I same _ o.j (atJ o _ _ _) (putAvoid o u'c bc zc')
      p' pr' (putAvoid o up' bp zp')⟩
  have n3 : ¬ Uses x3.x b := putAvoid o ab ub (noB z mz)
  have n4 : ¬ Uses x4.x a := putAvoid o u'a (Ne.symm ab) (noA z' mz')
  exact five x0 x1 x2 x3 x4
    (tailDistinct o a b v w (ns _ x0.listed x0.score) vw)
    (tailDistinct o a b v c (ns _ x0.listed x0.score) vc)
    (detected b ⟨o.j,atJ o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (tailDistinct o a b w c (ns _ x1.listed x1.score) wc)
    (detected b ⟨o.j,atJ o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (detected b ⟨o.j,atJ o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (detected a ⟨o.i,atI o _ _ _⟩ n4)

private theorem presentOneLight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (o : Rows)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (de : I.b 2 ≠ I.b 3) (kc : I.a o.k = I.b 0)
    (ab : I.a o.i ≠ I.a o.j) (ac : I.a o.i ≠ I.b 0) (bc : I.a o.j ≠ I.b 0)
    (alight : I.a o.i = I.b 2 ∨ I.a o.i = I.b 3)
    (b2 : I.a o.j ≠ I.b 2) (b3 : I.a o.j ≠ I.b 3)
    (ns : ∀ x, ListedLeft L x → Qualifies x D r → ¬ Short x) :
    Certificate L D r := by
  let a := I.a o.i
  let b := I.a o.j
  let c := I.b 0
  obtain ⟨v,w,mv,mw,vc,wc,vw⟩ := avoidOne I.hL o.k c
  have ma : a ∈ L (.left o.i) := I.listedA o.i
  have mb : b ∈ L (.left o.j) := I.listedA o.j
  have mc : c ∈ L (.left o.k) := Eq.mp (congrArg (fun z : Fin n => z ∈ L (.left o.k)) kc) (I.listedA o.k)
  let x0 : Good L D r := ⟨put o a b v,putListed o ma mb mv,bothLeftFreeDouble I o same v ac bc vc⟩
  let x1 : Good L D r := ⟨put o a b w,putListed o ma mb mw,bothLeftFreeDouble I o same w ac bc wc⟩
  let y := put o a b c
  have ly : ListedLeft L y := putListed o ma mb mc
  -- All three left matches plus the other singleton on the all-request palette.
  have isBase : y = I.a := by
    funext t
    rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with h | h | h
    · subst t; exact atI o _ _ _
    · subst t; exact atJ o _ _ _
    · subst t; exact (atK o _ _ _).trans kc.symm
  have qy : Qualifies y D r := by
    rw [isBase]
    have wit : ∃ t : Fin 4, ¬ Uses y (I.b t) := by
      rcases alight with a2 | a3
      · exact ⟨3,putAvoid o (fun h => de (a2.symm.trans h)) b3 ce⟩
      · exact ⟨2,putAvoid o (fun h => de (h.symm.trans a3)) b2 cd⟩
    obtain ⟨t,ht⟩ := wit
    have hm : ¬ Uses I.a (I.b t) := by rw [← isBase]; exact ht
    exact FlexK34.Seven.scoreThreeOne I t hm
  let x2 : Good L D r := ⟨y,ly,qy⟩
  obtain ⟨u,mu,u2,u3⟩ := avoidTwo I.hL o.i (I.b 2) (I.b 3)
  let f := put o u b c
  have fk : f o.k = I.a o.k := (atK o _ _ _).trans kc.symm
  let x3 : Good L D r := ⟨f,putListed o mu mb mc,
    scoreTwoTwo I f o.j o.k o.jk (atJ o _ _ _) fk 2 3 (by decide)
      (putAvoid o u2 b2 cd) (putAvoid o u3 b3 ce)⟩
  have ua : u ≠ a := by
    rcases alight with e | e
    · exact fun h => u2 (h.trans e)
    · exact fun h => u3 (h.trans e)
  have n3 : ¬ Uses f a := putAvoid o ua (Ne.symm ab) (Ne.symm ac)
  obtain ⟨g,mg,gc,ga⟩ := avoidTwo I.hL o.i c a
  obtain ⟨h,mh,hc,ha⟩ := avoidTwo I.hL o.k c a
  let f' := put o g b h
  have n4 : ¬ Uses f' a := putAvoid o ga (Ne.symm ab) ha
  have n4c : ¬ Uses f' c := putAvoid o gc bc hc
  let x4 : Good L D r := ⟨f',putListed o mg mb mh,
    scoreDoubleAndSingle I same f' o.j (atJ o _ _ _) n4c a alight n4⟩
  exact five x0 x1 x2 x3 x4
    (tailDistinct o a b v w (ns _ x0.listed x0.score) vw)
    (tailDistinct o a b v c (ns _ x0.listed x0.score) vc)
    (detected a ⟨o.i,atI o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (tailDistinct o a b w c (ns _ x1.listed x1.score) wc)
    (detected a ⟨o.i,atI o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (detected a ⟨o.i,atI o _ _ _⟩ n3) (detected a ⟨o.i,atI o _ _ _⟩ n4)
    (detected c ⟨o.k,atK o _ _ _⟩ n4c)

private theorem presentBothLight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (o : Rows)
    (same : I.b 1 = I.b 0) (ab : I.a o.i ≠ I.a o.j)
    (ac : I.a o.i ≠ I.b 0) (bc : I.a o.j ≠ I.b 0)
    (alight : I.a o.i = I.b 2 ∨ I.a o.i = I.b 3)
    (blight : I.a o.j = I.b 2 ∨ I.a o.j = I.b 3)
    (noA : ∀ t, t ∈ L (.left o.k) → t ≠ I.a o.i)
    (noB : ∀ t, t ∈ L (.left o.k) → t ≠ I.a o.j)
    (ns : ∀ x, ListedLeft L x → Qualifies x D r → ¬ Short x) :
    Certificate L D r := by
  let a := I.a o.i
  let b := I.a o.j
  let c := I.b 0
  obtain ⟨v,w,mv,mw,vc,wc,vw⟩ := avoidOne I.hL o.k c
  obtain ⟨u,mu,uc,ub⟩ := avoidTwo I.hL o.j c b
  obtain ⟨z,mz,zc,za⟩ := avoidTwo I.hL o.i c a
  have ma : a ∈ L (.left o.i) := I.listedA o.i
  have mb : b ∈ L (.left o.j) := I.listedA o.j
  let x0 : Good L D r := ⟨put o a b v,putListed o ma mb mv,bothLeftFreeDouble I o same v ac bc vc⟩
  let x1 : Good L D r := ⟨put o a b w,putListed o ma mb mw,bothLeftFreeDouble I o same w ac bc wc⟩
  have nb2 : ¬ Uses (put o a u v) b := putAvoid o ab ub (noB v mv)
  have nb3 : ¬ Uses (put o a u w) b := putAvoid o ab ub (noB w mw)
  have na4 : ¬ Uses (put o z b v) a := putAvoid o za (Ne.symm ab) (noA v mv)
  let x2 : Good L D r := ⟨put o a u v,putListed o ma mu mv,
    scoreDoubleAndSingle I same _ o.i (atI o _ _ _) (putAvoid o ac uc vc) b blight nb2⟩
  let x3 : Good L D r := ⟨put o a u w,putListed o ma mu mw,
    scoreDoubleAndSingle I same _ o.i (atI o _ _ _) (putAvoid o ac uc wc) b blight nb3⟩
  let x4 : Good L D r := ⟨put o z b v,putListed o mz mb mv,
    scoreDoubleAndSingle I same _ o.j (atJ o _ _ _) (putAvoid o zc bc vc) a alight na4⟩
  exact five x0 x1 x2 x3 x4
    (tailDistinct o a b v w (ns _ x0.listed x0.score) vw)
    (detected b ⟨o.j,atJ o _ _ _⟩ nb2) (detected b ⟨o.j,atJ o _ _ _⟩ nb3)
    (detected a ⟨o.i,atI o _ _ _⟩ na4)
    (detected b ⟨o.j,atJ o _ _ _⟩ nb2) (detected b ⟨o.j,atJ o _ _ _⟩ nb3)
    (detected a ⟨o.i,atI o _ _ _⟩ na4)
    (tailDistinct o a u v w (ns _ x2.listed x2.score) vw)
    (detected a ⟨o.i,atI o _ _ _⟩ na4)
    (detected a ⟨o.i,atI o _ _ _⟩ na4)

/-- Full distinct-left 211 arm when one left vertex requests the double. -/
theorem doublePresent {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (de : I.b 2 ≠ I.b 3) (ad : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (k : Fin 3) (kc : I.a k = I.b 0) : Certificate L D r := by
  classical
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (lx : ListedLeft L x) (qx : Qualifies x D r) : ¬ Short x :=
      fun h => short ⟨x,lx,h,qx⟩
    obtain ⟨i,j,ki,kj,ij⟩ := otherRows k
    let o : Rows := ⟨i,j,k,ij,Ne.symm ki,Ne.symm kj⟩
    have ac : I.a i ≠ I.b 0 := fun e => ad i k (Ne.symm ki) (e.trans kc.symm)
    have bc : I.a j ≠ I.b 0 := fun e => ad j k (Ne.symm kj) (e.trans kc.symm)
    have ab : I.a i ≠ I.a j := ad i j ij
    have noA (z : Fin n) (mz : z ∈ L (.left k)) : z ≠ I.a i := by
      intro e
      let x := put o (I.a i) (I.a j) z
      have lx : ListedLeft L x := putListed o (I.listedA i) (I.listedA j) mz
      have qx := bothLeftFreeDouble I o same z ac bc (fun h => ac (e.symm.trans h))
      have sh := collision x i k (Ne.symm ki)
        ((atI o _ _ _).trans (e.symm.trans (atK o _ _ _).symm))
      exact ns x lx qx sh
    have noB (z : Fin n) (mz : z ∈ L (.left k)) : z ≠ I.a j := by
      intro e
      let x := put o (I.a i) (I.a j) z
      have lx : ListedLeft L x := putListed o (I.listedA i) (I.listedA j) mz
      have qx := bothLeftFreeDouble I o same z ac bc (fun h => bc (e.symm.trans h))
      have sh := collision x j k (Ne.symm kj)
        ((atJ o _ _ _).trans (e.symm.trans (atK o _ _ _).symm))
      exact ns x lx qx sh
    by_cases ai : I.a i = I.b 2 ∨ I.a i = I.b 3
    · by_cases bj : I.a j = I.b 2 ∨ I.a j = I.b 3
      · exact presentBothLight I o same ab ac bc ai bj noA noB ns
      · exact presentOneLight I o same cd ce de kc ab ac bc ai
          (fun h => bj (Or.inl h)) (fun h => bj (Or.inr h)) ns
    · by_cases bj : I.a j = I.b 2 ∨ I.a j = I.b 3
      · let flip : Rows := ⟨j,i,k,Ne.symm ij,Ne.symm kj,Ne.symm ki⟩
        exact presentOneLight I flip same cd ce de kc (Ne.symm ab) bc ac bj
          (fun h => ai (Or.inl h)) (fun h => ai (Or.inr h)) ns
      · exact presentNeitherLight I o same cd ce de kc ab ac bc
          (fun h => ai (Or.inl h)) (fun h => ai (Or.inr h))
          (fun h => bj (Or.inl h)) (fun h => bj (Or.inr h)) noA noB ns

/-- The two distinct-left cases of pattern 211, on the original seven requests. -/
theorem distinctLeft211 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (de : I.b 2 ≠ I.b 3) (ad : ∀ i j, i ≠ j → I.a i ≠ I.a j) :
    Certificate L D r := by
  classical
  by_cases has : ∃ i, I.a i = I.b 0
  · obtain ⟨i,hi⟩ := has
    exact doublePresent I same cd ce de ad i hi
  · exact doubleAbsent I same de ad (fun i hi => has ⟨i,hi⟩)

/-- Pattern 211 with no assumption on the left request colors. -/
theorem pattern211 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.b 1 = I.b 0) (cd : I.b 0 ≠ I.b 2) (ce : I.b 0 ≠ I.b 3)
    (de : I.b 2 ≠ I.b 3) : Certificate L D r := by
  classical
  by_cases repeated : ∃ i j : Fin 3, i ≠ j ∧ I.a i = I.a j
  · obtain ⟨i,j,ij,eq⟩ := repeated
    exact FlexK34.Seven.doubleAndSinglesRepeatedLeft I same cd ce i j ij eq
  · exact distinctLeft211 I same cd ce de (fun i j ij eq => repeated ⟨i,j,ij,eq⟩)

end FlexK34.Seven211
