import FlexK34FiveOneFour

/-! Private unchecked total-five (2,3) case proofs. -/
namespace FlexK34.FiveTwoThree

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

/-- The five original requested vertices; no change to the request or lists. -/
structure Instance {n : Nat} (L : ListAssignment (Fin n))
    (D : List Vertex) (r : Request (Fin n) D) where
  hL : ThreeElementLists L
  hr : ValidRequest L D r
  len : D.length = 5
  i : Fin 3
  j : Fin 3
  p : Fin 4
  q : Fin 4
  s : Fin 4
  ij : i ≠ j
  pq : p ≠ q
  ps : p ≠ s
  qs : q ≠ s
  hi : Vertex.left i ∈ D
  hj : Vertex.left j ∈ D
  hp : Vertex.right p ∈ D
  hq : Vertex.right q ∈ D
  hs : Vertex.right s ∈ D

namespace Instance

def a {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.left I.i,I.hi⟩

def b {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.left I.j,I.hj⟩

def c {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.right I.p,I.hp⟩

def d {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Fin n := r ⟨Vertex.right I.s,I.hs⟩

def flip {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex} {r : Request (Fin n) D}
    (I : Instance L D r) : Instance L D r :=
  ⟨I.hL,I.hr,I.len,I.j,I.i,I.p,I.q,I.s,Ne.symm I.ij,I.pq,I.ps,I.qs,
    I.hj,I.hi,I.hp,I.hq,I.hs⟩

end Instance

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

private theorem fixedAndDouble {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.c = r ⟨Vertex.right I.q,I.hq⟩)
    (x : Choice n) (avoid : ¬ Uses x I.c) (i : Fin 3) (hi : Vertex.left i ∈ D)
    (fix : x i = r ⟨Vertex.left i,hi⟩) : Qualifies x D r := by
  have other : ¬ Uses x (r ⟨Vertex.right I.q,I.hq⟩) := by rw [← same]; exact avoid
  exact threeMatches I.len (.left i) (.right I.p) (.right I.q)
    (leftRightNe i I.p) (leftRightNe i I.q) (rightNe I.pq) hi I.hp I.hq fix avoid other

private theorem bothAndOne {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (x : Choice n) (a : x I.i = I.a) (b : x I.j = I.b)
    (p : Fin 4) (hp : Vertex.right p ∈ D)
    (avoid : ¬ Uses x (r ⟨Vertex.right p,hp⟩)) : Qualifies x D r :=
  threeMatches I.len (.left I.i) (.left I.j) (.right p)
    (leftNe I.ij) (leftRightNe I.i p) (leftRightNe I.j p) I.hi I.hj hp a b avoid

private theorem rightAll {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n)
    (c : ¬ Uses x I.c) (q : ¬ Uses x (r ⟨Vertex.right I.q,I.hq⟩))
    (d : ¬ Uses x I.d) : Qualifies x D r :=
  threeMatches I.len (.right I.p) (.right I.q) (.right I.s)
    (rightNe I.pq) (rightNe I.ps) (rightNe I.qs) I.hp I.hq I.hs c q d

/-- Pattern 3: the frozen majority-color ban, counting three vertices. -/
theorem threeEqualRight {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (sameQ : I.c = r ⟨Vertex.right I.q,I.hq⟩) (sameS : I.c = I.d) : Certificate L D r :=
  FlexK34.FiveOneFour.atLeastThreeSame I.hL I.len I.p I.q I.s
    I.pq I.ps I.qs I.hp I.hq I.hs sameQ sameS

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

-- Orient the left requests so that the first one differs from the double.
private theorem doubleOrdered {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.c = r ⟨Vertex.right I.q,I.hq⟩) (cd : I.c ≠ I.d)
    (ac : I.a ≠ I.c) : Certificate L D r := by
  classical
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (l : ListedLeft L x) (q : Qualifies x D r) : ¬ Short x :=
      fun s => short ⟨x,l,s,q⟩
    obtain ⟨k,ik,jk⟩ := thirdRow I.i I.j I.ij
    let o : Rows := ⟨I.i,I.j,k,I.ij,ik,jk⟩
    have ma : I.a ∈ L (.left I.i) := I.hr ⟨Vertex.left I.i,I.hi⟩
    have mb : I.b ∈ L (.left I.j) := I.hr ⟨Vertex.left I.j,I.hj⟩
    have qa (x : Choice n) (fix : x o.i = I.a) (avoid : ¬ Uses x I.c) : Qualifies x D r :=
      fixedAndDouble I same x avoid I.i I.hi fix
    have fifth : ∃ x, ListedLeft L x ∧ Qualifies x D r ∧
        ∀ y : Choice n, y o.i = I.a → ¬ Uses y I.c → ¬ Same y x := by
      by_cases bc : I.b = I.c
      · by_cases ad : I.a = I.d
        · have safe (i : Fin 3) : ∃ w, w ∈ L (.left i) ∧ w ≠ I.c ∧ w ≠ I.d :=
            avoidTwo I.hL i I.c I.d
          let x : Choice n := fun i => Classical.choose (safe i)
          have spec (i : Fin 3) : x i ∈ L (.left i) ∧ x i ≠ I.c ∧ x i ≠ I.d :=
            Classical.choose_spec (safe i)
          have nc : ¬ Uses x I.c := fun ⟨i,h⟩ => (spec i).2.1 h
          have nd : ¬ Uses x I.d := fun ⟨i,h⟩ => (spec i).2.2 h
          have nq : ¬ Uses x (r ⟨Vertex.right I.q,I.hq⟩) := by rw [← same]; exact nc
          refine ⟨x,fun i => (spec i).1,rightAll I x nc nq nd, ?_⟩
          intro y hf _ e
          exact nd ((e I.d).mp ⟨o.i,hf.trans ad⟩)
        · obtain ⟨w,mw,wd,_⟩ := avoidTwo I.hL k I.d I.d
          let x := put o I.a I.b w
          have nd : ¬ Uses x I.d := putAvoid o ad (fun h => cd (bc.symm.trans h)) wd
          refine ⟨x,putListed o ma mb mw,
            bothAndOne I x (atI o _ _ _) (atJ o _ _ _) I.s I.hs nd, ?_⟩
          intro y _ nc eq
          exact nc ((eq I.c).mpr ⟨o.j,(atJ o _ _ _).trans bc⟩)
      · obtain ⟨v,mv,vc,_⟩ := avoidTwo I.hL k I.c I.c
        have ba : I.b ≠ I.a := by
          intro eq
          let z := put o I.a I.b v
          have nc : ¬ Uses z I.c := putAvoid o ac bc vc
          have sh : Short z :=
            collision z o.i o.j o.ij ((atI o _ _ _).trans (eq.symm.trans (atJ o _ _ _).symm))
          exact ns z (putListed o ma mb mv) (qa z (atI o _ _ _) nc) sh
        have va : v ≠ I.a := by
          intro eq
          let z := put o I.a I.b v
          have nc : ¬ Uses z I.c := putAvoid o ac bc vc
          have sh : Short z :=
            collision z o.i o.k o.ik ((atI o _ _ _).trans (eq.symm.trans (atK o _ _ _).symm))
          exact ns z (putListed o ma mb mv) (qa z (atI o _ _ _) nc) sh
        obtain ⟨u,mu,uc,ua⟩ := avoidTwo I.hL I.i I.c I.a
        let x := put o u I.b v
        have nc : ¬ Uses x I.c := putAvoid o uc bc vc
        have na : ¬ Uses x I.a := putAvoid o ua ba va
        refine ⟨x,putListed o mu mb mv,fixedAndDouble I same x nc I.j I.hj (atJ o _ _ _), ?_⟩
        intro y hf _ eq
        exact na ((eq I.a).mp ⟨o.i,hf⟩)
    obtain ⟨x,lx,qx,new⟩ := fifth
    exact fixedBanWithExtra I.hL o I.a I.c ma ac qa ns x lx qx new

/-- Pattern 21, all configurations of the left request colors. -/
theorem doubleAndSingle {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (same : I.c = r ⟨Vertex.right I.q,I.hq⟩) (cd : I.c ≠ I.d) : Certificate L D r := by
  by_cases ac : I.a = I.c
  · by_cases bc : I.b = I.c
    · obtain ⟨k,ik,jk⟩ := thirdRow I.i I.j I.ij
      let o : Rows := ⟨I.i,I.j,k,I.ij,ik,jk⟩
      obtain ⟨v,mv,vd,_⟩ := avoidTwo I.hL k I.d I.d
      let x := put o I.a I.b v
      have nd : ¬ Uses x I.d := putAvoid o (fun h => cd (ac.symm.trans h))
        (fun h => cd (bc.symm.trans h)) vd
      have sh : Short x :=
        collision x o.i o.j o.ij ((atI o _ _ _).trans ((ac.trans bc.symm).trans (atJ o _ _ _).symm))
      exact Or.inl ⟨x,putListed o (I.hr ⟨Vertex.left I.i,I.hi⟩)
          (I.hr ⟨Vertex.left I.j,I.hj⟩) mv,sh,
        bothAndOne I x (atI o _ _ _) (atJ o _ _ _) I.s I.hs nd⟩
    · exact doubleOrdered I.flip same cd bc
  · exact doubleOrdered I same cd ac

/-- Pattern 111, equal left requests: fix both and leave a right color free. -/
theorem distinctRightEqualLeft {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (I : Instance L D r)
    (cd : I.c ≠ I.d) (ab : I.a = I.b) : Certificate L D r := by
  obtain ⟨k,ik,jk⟩ := thirdRow I.i I.j I.ij
  let o : Rows := ⟨I.i,I.j,k,I.ij,ik,jk⟩
  have ma : I.a ∈ L (.left I.i) := I.hr ⟨Vertex.left I.i,I.hi⟩
  have mb : I.b ∈ L (.left I.j) := I.hr ⟨Vertex.left I.j,I.hj⟩
  have shortWith (p : Fin 4) (hp : Vertex.right p ∈ D)
      (avoid : I.a ≠ r ⟨Vertex.right p,hp⟩) : Certificate L D r := by
    let ban := r ⟨Vertex.right p,hp⟩
    obtain ⟨v,mv,nv,_⟩ := avoidTwo I.hL k ban ban
    let x := put o I.a I.b v
    have sh : Short x := collision x o.i o.j o.ij
      ((atI o _ _ _).trans (ab.trans (atJ o _ _ _).symm))
    have free : ¬ Uses x ban := putAvoid o avoid (fun h => avoid (ab.trans h)) nv
    exact Or.inl ⟨x,putListed o ma mb mv,sh,
      bothAndOne I x (atI o _ _ _) (atJ o _ _ _) p hp free⟩
  by_cases ac : I.a = I.c
  · exact shortWith I.s I.hs (fun h => cd (ac.symm.trans h))
  · exact shortWith I.p I.hp ac

/-- Distinct alternatives in one row of the 111 argument can have the
    same palette with the fixed color b only by exchanging the free entries. -/
theorem swappedFreeColors {n : Nat} {b u v u' v' : Fin n}
    (diff : u ≠ u') (ub : u ≠ b) (ub' : u' ≠ b)
    (same : ∀ t : Fin n, (t = b ∨ t = u ∨ t = v) ↔ (t = b ∨ t = u' ∨ t = v')) :
    v = u' ∧ v' = u := by
  constructor
  · have uses := (same u').mpr (Or.inr (Or.inl rfl))
    rcases uses with h | h | h
    · exact (ub' h).elim
    · exact (diff h.symm).elim
    · exact h.symm
  · have uses := (same u).mp (Or.inr (Or.inl rfl))
    rcases uses with h | h | h
    · exact (ub h).elim
    · exact (diff h).elim
    · exact h.symm

end FlexK34.FiveTwoThree
