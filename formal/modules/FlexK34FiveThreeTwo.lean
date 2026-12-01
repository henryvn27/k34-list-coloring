import FlexK34OddSmall

/-! Private unchecked (3,2) source. The short-or-five interface is unchanged. -/
namespace FlexK34.FiveThreeTwo

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

/-- Names all five requested vertices on the original domain. -/
structure Instance {n : Nat} (L : ListAssignment (Fin n))
    (D : List Vertex) (r : Request (Fin n) D) where
  hL : ThreeElementLists L
  hr : ValidRequest L D r
  len : D.length = 5
  leftMem : ∀ i : Fin 3, Vertex.left i ∈ D
  p : Fin 4
  q : Fin 4
  pq : p ≠ q
  hp : Vertex.right p ∈ D
  hq : Vertex.right q ∈ D

private theorem leftNe {i j : Fin 3} (h : i ≠ j) : Vertex.left i ≠ Vertex.left j := by
  intro e
  injection e with he
  exact h he

private theorem rightNe {i j : Fin 4} (h : i ≠ j) : Vertex.right i ≠ Vertex.right j := by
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

private theorem threeMatches {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 5) (a b c : Vertex)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (pa : PotentialMatch x a (r ⟨a,ha⟩))
    (pb : PotentialMatch x b (r ⟨b,hb⟩))
    (pc : PotentialMatch x c (r ⟨c,hc⟩)) : Qualifies x D r := by
  have one : ([c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.Pairwise.nil⟩
    intro h
    cases h
  have two : ([b,c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,one⟩
    intro h
    exact bc (onlyOne h)
  have three : ([a,b,c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,two⟩
    intro h
    rcases List.mem_cons.mp h with he | ht
    · exact ab he
    · exact ac (onlyOne ht)
  refine ⟨[a,b,c],three, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with e | hv
    · subst v; exact ⟨ha,pa⟩
    · rcases List.mem_cons.mp hv with e | hv
      · subst v; exact ⟨hb,pb⟩
      · have e := onlyOne hv
        subst v
        exact ⟨hc,pc⟩
  · rw [hD]
    exact (by decide : (5 : Nat) ≤ 2 * 3)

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


namespace Instance

def a {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) (i : Fin 3) : Fin n := r ⟨Vertex.left i,I.leftMem i⟩

def c {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.right I.p,I.hp⟩

def d {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.right I.q,I.hq⟩

theorem listedA {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : ListedLeft L I.a :=
  fun i => I.hr ⟨Vertex.left i,I.leftMem i⟩

end Instance

private theorem otherRows : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  refine all3 ?_ ?_ ?_
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private theorem scoreBase {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Qualifies I.a D r :=
  threeMatches I.len (.left 0) (.left 1) (.left 2) (leftNe (by decide)) (leftNe (by decide))
    (leftNe (by decide)) (I.leftMem 0) (I.leftMem 1) (I.leftMem 2) rfl rfl rfl

private theorem scoreDouble {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (same : I.c = I.d) (x : Choice n)
    (i : Fin 3) (fix : x i = I.a i) (miss : ¬ Uses x I.c) : Qualifies x D r := by
  have missD : ¬ Uses x I.d := by rw [← same]; exact miss
  exact threeMatches I.len (.left i) (.right I.p) (.right I.q)
    (leftRightNe i I.p) (leftRightNe i I.q) (rightNe I.pq)
    (I.leftMem i) I.hp I.hq fix miss missD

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

/-- Pattern 2: both right vertices request the same color. -/
theorem equalRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (same : I.c = I.d) : Certificate L D r := by
  classical
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (l : ListedLeft L x) (q : Qualifies x D r) : ¬ Short x :=
      fun h => short ⟨x,l,h,q⟩
    have adistinct (i j : Fin 3) (ij : i ≠ j) : I.a i ≠ I.a j :=
      fun he => ns I.a I.listedA (scoreBase I) (collision I.a i j ij he)
    have available : ∃ i, I.a i ≠ I.c := by
      by_cases h : ∃ i, I.a i ≠ I.c
      · exact h
      · have all (i : Fin 3) : I.a i = I.c := by
          by_cases e : I.a i = I.c
          · exact e
          · exact (h ⟨i,e⟩).elim
        exact (adistinct 0 1 (by decide) ((all 0).trans (all 1).symm)).elim
    obtain ⟨i,ic⟩ := available
    obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
    let o : Rows := ⟨i,j,k,ij,ik,jk⟩
    have fifth : ∃ x, ListedLeft L x ∧ Qualifies x D r ∧
        ∀ y : Choice n, y i = I.a i → ¬ Uses y I.c → ¬ Same y x := by
      by_cases present : Uses I.a I.c
      · refine ⟨I.a,I.listedA,scoreBase I, ?_⟩
        intro y _ nc eq
        exact nc ((eq I.c).mpr present)
      · have jc : I.a j ≠ I.c := fun e => present ⟨j,e⟩
        obtain ⟨v,mv,vc,_⟩ := avoidTwo I.hL k I.c I.c
        have va : v ≠ I.a i := by
          intro e
          let y := put o (I.a i) (I.a j) v
          have ly : ListedLeft L y := putListed o (I.listedA i) (I.listedA j) mv
          have qy := scoreDouble I same y i (atI o _ _ _) (putAvoid o ic jc vc)
          have sh : Short y := collision y i k ik
            ((atI o _ _ _).trans (e.symm.trans (atK o _ _ _).symm))
          exact ns y ly qy sh
        obtain ⟨u,mu,uc,ua⟩ := avoidTwo I.hL i I.c (I.a i)
        let x := put o u (I.a j) v
        have xa : ¬ Uses x (I.a i) := putAvoid o ua (adistinct j i (Ne.symm ij)) va
        refine ⟨x,putListed o mu (I.listedA j) mv,
          scoreDouble I same x j (atJ o _ _ _) (putAvoid o uc jc vc), ?_⟩
        intro y fy _ eq
        exact xa ((eq (I.a i)).mp ⟨i,fy⟩)
    obtain ⟨x,lx,qx,sep⟩ := fifth
    exact fixedBanWithExtra I.hL o (I.a i) I.c (I.listedA i) ic
      (fun y fy ny => scoreDouble I same y i fy ny) ns x lx qx sep

private theorem scorePair {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n) (i : Fin 3)
    (still : ∀ j, j ≠ i → x j = I.a j)
    (p : Fin 4) (hp : Vertex.right p ∈ D)
    (miss : ¬ Uses x (r ⟨Vertex.right p,hp⟩)) : Qualifies x D r := by
  obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
  exact threeMatches I.len (.left j) (.left k) (.right p)
    (leftNe jk) (leftRightNe j p) (leftRightNe k p)
    (I.leftMem j) (I.leftMem k) hp (still j (Ne.symm ij)) (still k (Ne.symm ik)) miss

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
    (alts : Fin 4 → Alternative I)
    (keys : ∀ i j, (alts i).row = (alts j).row → (alts i).color = (alts j).color → i = j) :
    Certificate L D r := by
  let xs : Fin 5 → Choice n := Fin.cases I.a (fun i => AlternateChoice (alts i))
  have listed : ∀ i, ListedLeft L (xs i) := by
    intro i
    refine Fin.cases I.listedA (fun j => ?_) i
    exact changeListed I.listedA (alts j).inList
  have score : ∀ i, Qualifies (xs i) D r := by
    intro i
    refine Fin.cases (scoreBase I) (fun j => ?_) i
    exact (alts j).score
  have baseApart (j : Fin 4) : ¬ Same I.a (AlternateChoice (alts j)) := by
    intro eq
    exact altMissing adistinct (alts j)
      ((eq (I.a (alts j).row)).mp ⟨(alts j).row,rfl⟩)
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

private theorem qualifiesWithBan {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (i : Fin 3) (u b : Fin n)
    (isRight : b = I.c ∨ b = I.d) (ub : u ≠ b)
    (other : ∀ j, j ≠ i → I.a j ≠ b) : Qualifies (changeAt I.a i u) D r := by
  have fixed (j : Fin 3) (h : j ≠ i) : changeAt I.a i u j = I.a j := unchanged _ _ h
  have miss : ¬ Uses (changeAt I.a i u) b := changeAvoid ub other
  rcases isRight with eq | eq
  · have free : ¬ Uses (changeAt I.a i u) I.c := by rw [← eq]; exact miss
    exact scorePair I _ i fixed I.p I.hp free
  · have free : ¬ Uses (changeAt I.a i u) I.d := by rw [← eq]; exact miss
    exact scorePair I _ i fixed I.q I.hq free

private def Outside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (i : Fin 3) : Prop :=
  I.a i ≠ I.c ∧ I.a i ≠ I.d

private theorem atLeastOneOutside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j) : ∃ i, Outside I i := by
  classical
  by_cases h : ∃ i, Outside I i
  · exact h
  · have inPair (i : Fin 3) : I.a i = I.c ∨ I.a i = I.d := by
      by_cases hc : I.a i = I.c
      · exact Or.inl hc
      · by_cases hd : I.a i = I.d
        · exact Or.inr hd
        · exact (h ⟨i,hc,hd⟩).elim
    rcases inPair 0 with h0 | h0 <;> rcases inPair 1 with h1 | h1 <;>
      rcases inPair 2 with h2 | h2 <;>
      first
      | exact (adistinct 0 1 (by decide) (h0.trans h1.symm)).elim
      | exact (adistinct 0 2 (by decide) (h0.trans h2.symm)).elim
      | exact (adistinct 1 2 (by decide) (h1.trans h2.symm)).elim

private theorem outsidePairArm {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (cd : I.c ≠ I.d)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (o : Rows) (oi : Outside I o.i) (oj : Outside I o.j) : Certificate L D r := by
  have outsideBan (t : Fin 3) (ot : Outside I t) {b : Fin n}
      (br : b = I.c ∨ b = I.d) : I.a t ≠ b := by
    rcases br with e | e
    · rw [e]; exact ot.1
    · rw [e]; exact ot.2
  have scoreK (u : Fin n) : Qualifies (changeAt I.a o.k u) D r := by
    have keep (b : Fin n) (br : b = I.c ∨ b = I.d) :
        ∀ t, t ≠ o.k → I.a t ≠ b := by
      intro t nt
      rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with e | e | e
      · subst t; exact outsideBan o.i oi br
      · subst t; exact outsideBan o.j oj br
      · exact (nt e).elim
    by_cases uc : u = I.c
    · exact qualifiesWithBan I o.k u I.d (Or.inr rfl) (fun h => cd (uc.symm.trans h))
        (keep _ (Or.inr rfl))
    · exact qualifiesWithBan I o.k u I.c (Or.inl rfl) uc (keep _ (Or.inl rfl))
  have thirdBan : ∃ b, (b = I.c ∨ b = I.d) ∧ I.a o.k ≠ b := by
    by_cases h : I.a o.k = I.c
    · exact ⟨I.d,Or.inr rfl,fun e => cd (h.symm.trans e)⟩
    · exact ⟨I.c,Or.inl rfl,h⟩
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
  let x2 : Alternative I := ⟨o.i,u,mu,ui,qualifiesWithBan I o.i u b br ub fixI⟩
  let x3 : Alternative I := ⟨o.j,v,mv,vj,qualifiesWithBan I o.j v b br vb fixJ⟩
  exact packAlternatives I adistinct noShort (tab4 x0 x1 x2 x3)
    (fourKeys x0 x1 x2 x3 (fun _ => n01)
      (fun e => (o.ik e.symm).elim) (fun e => (o.jk e.symm).elim)
      (fun e => (o.ik e.symm).elim) (fun e => (o.jk e.symm).elim)
      (fun e => (o.ij e).elim))

private theorem insidePairArm {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r)
    (adistinct : ∀ i j, i ≠ j → I.a i ≠ I.a j)
    (noShort : ∀ y, ListedLeft L y → Qualifies y D r → ¬ Short y)
    (o : Rows)
    (jr : I.a o.j = I.c ∨ I.a o.j = I.d) (kr : I.a o.k = I.c ∨ I.a o.k = I.d) :
    Certificate L D r := by
  have fixJ (t : Fin 3) (tj : t ≠ o.j) : I.a t ≠ I.a o.j := adistinct t o.j tj
  have fixK (t : Fin 3) (tk : t ≠ o.k) : I.a t ≠ I.a o.k := adistinct t o.k tk
  obtain ⟨j0,j1,mj0,mj1,nj0,nj1,nj⟩ := avoidOne I.hL o.j (I.a o.j)
  obtain ⟨k0,k1,mk0,mk1,nk0,nk1,nk⟩ := avoidOne I.hL o.k (I.a o.k)
  let x0 : Alternative I := ⟨o.j,j0,mj0,nj0,qualifiesWithBan I o.j j0 _ jr nj0 fixJ⟩
  let x1 : Alternative I := ⟨o.j,j1,mj1,nj1,qualifiesWithBan I o.j j1 _ jr nj1 fixJ⟩
  let x2 : Alternative I := ⟨o.k,k0,mk0,nk0,qualifiesWithBan I o.k k0 _ kr nk0 fixK⟩
  let x3 : Alternative I := ⟨o.k,k1,mk1,nk1,qualifiesWithBan I o.k k1 _ kr nk1 fixK⟩
  exact packAlternatives I adistinct noShort (tab4 x0 x1 x2 x3)
    (fourKeys x0 x1 x2 x3 (fun _ => nj)
      (fun e => (o.jk e).elim) (fun e => (o.jk e).elim)
      (fun e => (o.jk e).elim) (fun e => (o.jk e).elim)
      (fun _ => nk))

/-- Pattern 11: handle all intersections with the two distinct right colors. -/
theorem distinctRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (cd : I.c ≠ I.d) : Certificate L D r := by
  classical
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (y : Choice n) (l : ListedLeft L y) (q : Qualifies y D r) : ¬ Short y :=
      fun h => short ⟨y,l,h,q⟩
    have adistinct (i j : Fin 3) (ne : i ≠ j) : I.a i ≠ I.a j :=
      fun eq => ns I.a I.listedA (scoreBase I) (collision I.a i j ne eq)
    obtain ⟨i,oi⟩ := atLeastOneOutside I adistinct
    obtain ⟨j,k,ij,ik,jk⟩ := otherRows i
    let o : Rows := ⟨i,j,k,ij,ik,jk⟩
    have inside (t : Fin 3) (inc : ¬ Outside I t) : I.a t = I.c ∨ I.a t = I.d := by
      by_cases hc : I.a t = I.c
      · exact Or.inl hc
      · by_cases hd : I.a t = I.d
        · exact Or.inr hd
        · exact (inc ⟨hc,hd⟩).elim
    by_cases oj : Outside I j
    · exact outsidePairArm I cd adistinct ns o oi oj
    · by_cases ok : Outside I k
      · let flip : Rows := ⟨i,k,j,ik,ij,Ne.symm jk⟩
        exact outsidePairArm I cd adistinct ns flip oi ok
      · exact insidePairArm I adistinct ns o (inside j oj) (inside k ok)

/-- Exactly the two right-color patterns of the (3,2) split. -/
theorem threeLeftTwoRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Certificate L D r := by
  by_cases h : I.c = I.d
  · exact equalRight I h
  · exact distinctRight I h

end FlexK34.FiveThreeTwo
