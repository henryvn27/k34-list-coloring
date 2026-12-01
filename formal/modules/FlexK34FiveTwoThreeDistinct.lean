import FlexK34FiveTwoThree

/-! Private, unchecked source for (2,3)/111 with distinct left colors. -/
namespace FlexK34.FiveTwoThreeDistinct

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall
open FlexK34.FiveTwoThree (Instance swappedFreeColors)

private theorem all3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) :
    ∀ i, P i := by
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

private def tab3 {α : Type} (a b c : α) : Fin 3 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))

private theorem tabInj {α : Type} {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ i j, tab3 a b c i = tab3 a b c j → i = j := by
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

private theorem listed {n : Nat} {L : ListAssignment (Fin n)} (o : Rows)
    {a b c : Fin n} (ma : a ∈ L (.left o.i)) (mb : b ∈ L (.left o.j))
    (mc : c ∈ L (.left o.k)) : ListedLeft L (put o a b c) := by
  intro t
  rcases coverRows o.i o.j o.k t o.ij o.ik o.jk with h | h | h
  · subst t; rw [atI]; exact ma
  · subst t; rw [atJ]; exact mb
  · subst t; rw [atK]; exact mc

private theorem used {n : Nat} (o : Rows) (a b c t : Fin n) :
    Uses (put o a b c) t ↔ t = a ∨ t = b ∨ t = c := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h
    rcases coverRows o.i o.j o.k i o.ij o.ik o.jk with e | e | e
    · subst i; exact Or.inl (hi.symm.trans (atI o a b c))
    · subst i; exact Or.inr (Or.inl (hi.symm.trans (atJ o a b c)))
    · subst i; exact Or.inr (Or.inr (hi.symm.trans (atK o a b c)))
  · intro h
    rcases h with e | e | e
    · exact ⟨o.i,(atI o a b c).trans e.symm⟩
    · exact ⟨o.j,(atJ o a b c).trans e.symm⟩
    · exact ⟨o.k,(atK o a b c).trans e.symm⟩

private theorem avoidChosenColor {n : Nat} (o : Rows) {a b c t : Fin n}
    (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) : ¬ Uses (put o a b c) t := by
  intro h
  rcases (used o a b c t).mp h with e | e | e
  · exact ha e.symm
  · exact hb e.symm
  · exact hc e.symm

private theorem avoidTwo {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) (a b : Fin n) :
    ∃ u, u ∈ L (.left i) ∧ u ≠ a ∧ u ≠ b := by
  let localLists : ListAssignment (Fin n) := fun _ => L (.left i)
  let x : Choice n := fun j => if j = 0 then a else b
  have sx : Short x := Or.inr (Or.inr (show x 1 = x 2 from rfl))
  obtain ⟨u,mu,nu⟩ := shortHasRoom (L := localLists) (fun _ => hL (.left i)) sx 0
  exact ⟨u,mu,fun h => nu ⟨0,h.symm⟩,fun h => nu ⟨1,h.symm⟩⟩

private theorem avoidOne {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) (a : Fin n) :
    ∃ u v, u ∈ L (.left i) ∧ v ∈ L (.left i) ∧ u ≠ a ∧ v ≠ a ∧ u ≠ v := by
  obtain ⟨u,mu,nu,_⟩ := avoidTwo hL i a a
  obtain ⟨v,mv,nv,vu⟩ := avoidTwo hL i a u
  exact ⟨u,v,mu,mv,nu,nv,Ne.symm vu⟩

private theorem rowThree {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) :
    ∃ u v w, u ∈ L (.left i) ∧ v ∈ L (.left i) ∧ w ∈ L (.left i) ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have nonempty : ∃ u, u ∈ L (.left i) := by
    generalize he : L (.left i) = l
    cases l with
    | nil =>
      have h := (hL (.left i)).2
      rw [he] at h
      cases h
    | cons u l => exact ⟨u,List.mem_cons.mpr (Or.inl rfl)⟩
  obtain ⟨u,mu⟩ := nonempty
  obtain ⟨v,w,mv,mw,vu,wu,vw⟩ := avoidOne hL i u
  exact ⟨u,v,w,mu,mv,mw,Ne.symm vu,Ne.symm wu,vw⟩

private def rIndex {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Fin 3 → Fin 4 := tab3 I.p I.q I.s

private theorem rIndexInj {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) :
    ∀ p q, rIndex I p = rIndex I q → p = q :=
  tabInj I.pq I.ps I.qs

private theorem rMem {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) :
    ∀ p, Vertex.right (rIndex I p) ∈ D :=
  all3 (P := fun p => Vertex.right (rIndex I p) ∈ D) I.hp I.hq I.hs

def rightColor {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (p : Fin 3) : Fin n :=
  r ⟨Vertex.right (rIndex I p),rMem I p⟩

def DistinctRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) : Prop :=
  ∀ p q, rightColor I p = rightColor I q → p = q

def InRight {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (u : Fin n) : Prop :=
  ∃ j, rightColor I j = u

private theorem rightVertexNe {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) {p q : Fin 3} (ne : p ≠ q) :
    Vertex.right (rIndex I p) ≠ Vertex.right (rIndex I q) := by
  intro e
  injection e with he
  exact ne (rIndexInj I p q he)

private theorem leftNe {i j : Fin 3} (ne : i ≠ j) : Vertex.left i ≠ Vertex.left j := by
  intro e
  injection e with he
  exact ne he

private theorem crossNe (i : Fin 3) (j : Fin 4) : Vertex.left i ≠ Vertex.right j := by
  intro h
  cases h

private theorem scoreThree {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (len : D.length = 5) (a b c : Vertex)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (qa : PotentialMatch x a (r ⟨a,ha⟩)) (qb : PotentialMatch x b (r ⟨b,hb⟩))
    (qc : PotentialMatch x c (r ⟨c,hc⟩)) : Qualifies x D r := by
  have single : ([c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.Pairwise.nil⟩
    intro h
    cases h
  have two : ([b,c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,single⟩
    intro h
    rcases List.mem_cons.mp h with e | e
    · exact bc e
    · cases e
  have three : ([a,b,c] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,two⟩
    intro h
    rcases List.mem_cons.mp h with e | h
    · exact ab e
    · rcases List.mem_cons.mp h with e | h
      · exact ac e
      · cases h
  refine ⟨[a,b,c],three, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with e | hv
    · subst v; exact ⟨ha,qa⟩
    · rcases List.mem_cons.mp hv with e | hv
      · subst v; exact ⟨hb,qb⟩
      · rcases List.mem_cons.mp hv with e | hv
        · subst v; exact ⟨hc,qc⟩
        · cases hv
  · rw [len]
    exact (by decide : (5 : Nat) ≤ 2 * 3)

private theorem twoLeftOne {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n)
    (ha : x I.i = I.a) (hb : x I.j = I.b) (p : Fin 3) (avoid : ¬ Uses x (rightColor I p)) :
    Qualifies x D r :=
  scoreThree I.len (.left I.i) (.left I.j) (.right (rIndex I p))
    (leftNe I.ij) (crossNe I.i _) (crossNe I.j _) I.hi I.hj (rMem I p) ha hb avoid

private theorem oneLeftTwo {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (x : Choice n)
    (i : Fin 3) (hi : Vertex.left i ∈ D) (fix : x i = r ⟨Vertex.left i,hi⟩)
    (p q : Fin 3) (ne : p ≠ q)
    (ap : ¬ Uses x (rightColor I p)) (aq : ¬ Uses x (rightColor I q)) :
    Qualifies x D r :=
  scoreThree I.len (.left i) (.right (rIndex I p)) (.right (rIndex I q))
    (crossNe i _) (crossNe i _) (rightVertexNe I ne) hi (rMem I p) (rMem I q) fix ap aq

private theorem pairOutside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I) (u : Fin n) :
    ∃ p q : Fin 3, p ≠ q ∧ u ≠ rightColor I p ∧ u ≠ rightColor I q := by
  by_cases h0 : u = rightColor I 0
  · exact ⟨1,2,by decide,
      fun h => (by decide : (0 : Fin 3) ≠ 1) (distinct _ _ (h0.symm.trans h)),
      fun h => (by decide : (0 : Fin 3) ≠ 2) (distinct _ _ (h0.symm.trans h))⟩
  · by_cases h1 : u = rightColor I 1
    · exact ⟨0,2,by decide,h0,
        fun h => (by decide : (1 : Fin 3) ≠ 2) (distinct _ _ (h1.symm.trans h))⟩
    · exact ⟨0,1,by decide,h0,h1⟩

private theorem twoColorsNotThree {α : Type} {a b c u v : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) (hc : c = u ∨ c = v) : False := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    first
    | exact ab (ha.trans hb.symm)
    | exact ac (ha.trans hc.symm)
    | exact bc (hb.trans hc.symm)

private theorem oneMiss {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I)
    (x : Choice n) (u v : Fin n)
    (cap : ∀ p, Uses x (rightColor I p) → rightColor I p = u ∨ rightColor I p = v) :
    ∃ p, ¬ Uses x (rightColor I p) := by
  classical
  by_cases h0 : Uses x (rightColor I 0)
  · by_cases h1 : Uses x (rightColor I 1)
    · by_cases h2 : Uses x (rightColor I 2)
      · exact (twoColorsNotThree
          (fun h => (by decide : (0 : Fin 3) ≠ 1) (distinct _ _ h))
          (fun h => (by decide : (0 : Fin 3) ≠ 2) (distinct _ _ h))
          (fun h => (by decide : (1 : Fin 3) ≠ 2) (distinct _ _ h))
          (cap 0 h0) (cap 1 h1) (cap 2 h2)).elim
      · exact ⟨2,h2⟩
    · exact ⟨1,h1⟩
  · exact ⟨0,h0⟩

private def Same {n : Nat} (x y : Choice n) : Prop := ∀ c, Uses x c ↔ Uses y c

private theorem lastDetermines {n : Nat} (o : Rows) {a b v w : Fin n}
    (va : v ≠ a) (vb : v ≠ b) (eq : Same (put o a b v) (put o a b w)) : v = w := by
  have has : Uses (put o a b v) v := ⟨o.k,atK o _ _ _⟩
  rcases (used o a b w v).mp ((eq v).mp has) with e | e | e
  · exact (va e).elim
  · exact (vb e).elim
  · exact e

private def pair {α : Type} (a b : α) : Bool → α
  | false => a
  | true => b

private theorem pairInj {α : Type} {a b : α} (ab : a ≠ b) :
    ∀ p q, pair a b p = pair a b q → p = q := by
  intro p q e
  cases p <;> cases q <;> simp_all [pair,Ne.symm ab]

private abbrev Late (m : Fin 5) : Prop := m = 3 ∨ m = 4
private def early (m : Fin 5) : Fin 3 := if m = 0 then 0 else if m = 1 then 1 else 2
private def late (m : Fin 5) : Bool := decide (m = 4)

private theorem earlyInj : ∀ p q : Fin 5, ¬ Late p → ¬ Late q → early p = early q → p = q := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem lateInj : ∀ p q : Fin 5, Late p → Late q → late p = late q → p = q := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem pack32 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (xs : Fin 3 → Choice n) (ys : Bool → Choice n)
    (gx : ∀ i, ListedLeft L (xs i) ∧ Qualifies (xs i) D r)
    (gy : ∀ j, ListedLeft L (ys j) ∧ Qualifies (ys j) D r)
    (sx : ∀ i j, Same (xs i) (xs j) → i = j) (sy : ∀ i j, Same (ys i) (ys j) → i = j)
    (apart : ∀ i j, ¬ Same (xs i) (ys j)) : Certificate L D r := by
  let fam : Fin 5 → Choice n := fun m => if Late m then ys (late m) else xs (early m)
  have fy (m : Fin 5) (hm : Late m) : fam m = ys (late m) := by simp only [fam,if_pos hm]
  have fx (m : Fin 5) (hm : ¬ Late m) : fam m = xs (early m) := by simp only [fam,if_neg hm]
  have gf (m) : ListedLeft L (fam m) ∧ Qualifies (fam m) D r := by
    by_cases hm : Late m
    · rw [fy m hm]; exact gy _
    · rw [fx m hm]; exact gx _
  refine Or.inr ⟨fam, ?_,fun m => (gf m).1,fun m => (gf m).2⟩
  intro p q eq
  change Same (fam p) (fam q) at eq
  by_cases hp : Late p
  · by_cases hq : Late q
    · rw [fy p hp,fy q hq] at eq
      exact lateInj p q hp hq (sy _ _ eq)
    · rw [fy p hp,fx q hq] at eq
      exact (apart _ _ (fun c => (eq c).symm)).elim
  · by_cases hq : Late q
    · rw [fx p hp,fy q hq] at eq
      exact (apart _ _ eq).elim
    · rw [fx p hp,fx q hq] at eq
      exact earlyInj p q hp hq (sx _ _ eq)

/-- The outside-color arm, oriented so the second left request is outside. -/
theorem outsideSecond {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I)
    (ab : I.a ≠ I.b) (out : ¬ InRight I I.b) : Certificate L D r := by
  classical
  have bout (p : Fin 3) : I.b ≠ rightColor I p := fun h => out ⟨p,h.symm⟩
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · obtain ⟨k,ik,jk⟩ := thirdRow I.i I.j I.ij
    let o : Rows := ⟨I.i,I.j,k,I.ij,ik,jk⟩
    have ma : I.a ∈ L (.left I.i) := I.hr ⟨Vertex.left I.i,I.hi⟩
    have mb : I.b ∈ L (.left I.j) := I.hr ⟨Vertex.left I.j,I.hj⟩
    have baseScore (v : Fin n) : Qualifies (put o I.a I.b v) D r := by
      let x := put o I.a I.b v
      have cap (p : Fin 3) (h : Uses x (rightColor I p)) :
          rightColor I p = I.a ∨ rightColor I p = v := by
        rcases (used o I.a I.b v _).mp h with h | h | h
        · exact Or.inl h
        · exact (bout p h.symm).elim
        · exact Or.inr h
      obtain ⟨p,miss⟩ := oneMiss I distinct x I.a v cap
      exact twoLeftOne I x (atI o _ _ _) (atJ o _ _ _) p miss
    have noA (v : Fin n) (mv : v ∈ L (.left k)) : v ≠ I.a := by
      intro h
      let x := put o I.a I.b v
      have sh : Short x := shortAt x o.i o.k o.ik
        ((atI o _ _ _).trans (h.symm.trans (atK o _ _ _).symm))
      exact short ⟨x,listed o ma mb mv,sh,baseScore v⟩
    have noB (v : Fin n) (mv : v ∈ L (.left k)) : v ≠ I.b := by
      intro h
      let x := put o I.a I.b v
      have sh : Short x := shortAt x o.j o.k o.jk
        ((atJ o _ _ _).trans (h.symm.trans (atK o _ _ _).symm))
      exact short ⟨x,listed o ma mb mv,sh,baseScore v⟩
    obtain ⟨z0,z1,z2,mz0,mz1,mz2,z01,z02,z12⟩ := rowThree I.hL k
    let z := tab3 z0 z1 z2
    have mz (t : Fin 3) : z t ∈ L (.left k) :=
      all3 (P := fun i => z i ∈ L (.left k)) mz0 mz1 mz2 t
    let xs (t : Fin 3) := put o I.a I.b (z t)
    have gx (t : Fin 3) : ListedLeft L (xs t) ∧ Qualifies (xs t) D r :=
      ⟨listed o ma mb (mz t),baseScore (z t)⟩
    have sx (t u : Fin 3) (e : Same (xs t) (xs u)) : t = u :=
      tabInj z01 z02 z12 t u (lastDetermines o (noA _ (mz t)) (noB _ (mz t)) e)
    have companion (u : Fin n) :
        ∃ v, v ∈ L (.left k) ∧ Qualifies (put o u I.b v) D r ∧
          Qualifies (put o u I.b u) D r := by
      obtain ⟨p,q,pq,up,uq⟩ := pairOutside I distinct u
      obtain ⟨v,mv,vp,vq⟩ := avoidTwo I.hL k (rightColor I p) (rightColor I q)
      refine ⟨v,mv, ?_, ?_⟩
      · exact oneLeftTwo I _ I.j I.hj (atJ o _ _ _) p q pq
          (avoidChosenColor o up (bout p) vp) (avoidChosenColor o uq (bout q) vq)
      · exact oneLeftTwo I _ I.j I.hj (atJ o _ _ _) p q pq
          (avoidChosenColor o up (bout p) up) (avoidChosenColor o uq (bout q) uq)
    obtain ⟨u0,u1,mu0,mu1,ua0,ua1,une⟩ := avoidOne I.hL I.i I.a
    obtain ⟨v0,mv0,q0,repeat0⟩ := companion u0
    obtain ⟨v1,mv1,q1,_⟩ := companion u1
    let y0 := put o u0 I.b v0
    let y1 := put o u1 I.b v1
    have ly0 : ListedLeft L y0 := listed o mu0 mb mv0
    have ly1 : ListedLeft L y1 := listed o mu1 mb mv1
    have ub0 : u0 ≠ I.b := by
      intro h
      exact short ⟨y0,ly0,shortAt y0 o.i o.j o.ij
        ((atI o _ _ _).trans (h.trans (atJ o _ _ _).symm)),q0⟩
    have ub1 : u1 ≠ I.b := by
      intro h
      exact short ⟨y1,ly1,shortAt y1 o.i o.j o.ij
        ((atI o _ _ _).trans (h.trans (atJ o _ _ _).symm)),q1⟩
    have notSame : ¬ Same y0 y1 := by
      intro h
      have swap : v0 = u1 ∧ v1 = u0 := by
        apply swappedFreeColors une ub0 ub1
        intro c
        have pe : (c = u0 ∨ c = I.b ∨ c = v0) ↔ (c = u1 ∨ c = I.b ∨ c = v1) :=
          ((used o u0 I.b v0 c).symm.trans (h c)).trans (used o u1 I.b v1 c)
        have perm (u v : Fin n) :
            (c = I.b ∨ c = u ∨ c = v) ↔ (c = u ∨ c = I.b ∨ c = v) := by
          constructor <;> intro e
          · rcases e with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
          · rcases e with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
        exact (perm u0 v0).trans (pe.trans (perm u1 v1).symm)
      have mk : u0 ∈ L (.left k) := by rw [← swap.2]; exact mv1
      let rep := put o u0 I.b u0
      have sh : Short rep := shortAt rep o.i o.k o.ik ((atI o _ _ _).trans (atK o _ _ _).symm)
      exact short ⟨rep,listed o mu0 mb mk,sh,repeat0⟩
    let ys := pair y0 y1
    have gy (j : Bool) : ListedLeft L (ys j) ∧ Qualifies (ys j) D r := by
      cases j
      · exact ⟨ly0,q0⟩
      · exact ⟨ly1,q1⟩
    have sy (j l : Bool) (e : Same (ys j) (ys l)) : j = l := by
      cases j <;> cases l
      · rfl
      · exact (notSame e).elim
      · exact (notSame (fun c => (e c).symm)).elim
      · rfl
    have missA (j : Bool) : ¬ Uses (ys j) I.a := by
      cases j
      · exact avoidChosenColor o ua0 (Ne.symm ab) (noA _ mv0)
      · exact avoidChosenColor o ua1 (Ne.symm ab) (noA _ mv1)
    exact pack32 xs ys gx gy sx sy
      (fun i j eq => missA j ((eq I.a).mp ⟨o.i,atI o _ _ _⟩))

/-- Either left request may be supplied as the outside one. -/
theorem atLeastOneOutside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I)
    (ab : I.a ≠ I.b) (out : (¬ InRight I I.a) ∨ (¬ InRight I I.b)) :
    Certificate L D r := by
  rcases out with ha | hb
  · exact outsideSecond I.flip distinct (Ne.symm ab) ha
  · exact outsideSecond I distinct ab hb

private theorem lastNoShort {n : Nat} (o : Rows) {a b v w : Fin n}
    (ns : ¬ Short (put o a b v)) (eq : Same (put o a b v) (put o a b w)) : v = w := by
  refine lastDetermines o ?_ ?_ eq
  · intro h
    exact ns (shortAt _ o.i o.k o.ik
      ((atI o _ _ _).trans (h.symm.trans (atK o _ _ _).symm)))
  · intro h
    exact ns (shortAt _ o.j o.k o.jk
      ((atJ o _ _ _).trans (h.symm.trans (atK o _ _ _).symm)))

/-- Both distinct left request colors also occur among the three right requests. -/
theorem bothInside {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I)
    (ab : I.a ≠ I.b) (ain : InRight I I.a) (bin : InRight I I.b) :
    Certificate L D r := by
  classical
  obtain ⟨p,pa⟩ := ain
  obtain ⟨q,qb⟩ := bin
  have pq : p ≠ q := by
    intro e
    subst q
    exact ab (pa.symm.trans qb)
  obtain ⟨s,ps,qs⟩ := thirdRow p q pq
  have as' : I.a ≠ rightColor I s := fun e => ps (distinct p s (pa.trans e))
  have bs' : I.b ≠ rightColor I s := fun e => qs (distinct q s (qb.trans e))
  have aq : I.a ≠ rightColor I q := fun e => ab (e.trans qb)
  have bp : I.b ≠ rightColor I p := fun e => ab (pa.symm.trans e.symm)
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (lx : ListedLeft L x) (qx : Qualifies x D r) : ¬ Short x :=
      fun sh => short ⟨x,lx,sh,qx⟩
    obtain ⟨k,ik,jk⟩ := thirdRow I.i I.j I.ij
    let o : Rows := ⟨I.i,I.j,k,I.ij,ik,jk⟩
    have ma : I.a ∈ L (.left I.i) := I.hr ⟨Vertex.left I.i,I.hi⟩
    have mb : I.b ∈ L (.left I.j) := I.hr ⟨Vertex.left I.j,I.hj⟩
    have scoreBoth (v : Fin n) (vs' : v ≠ rightColor I s) :
        Qualifies (put o I.a I.b v) D r :=
      twoLeftOne I _ (atI o _ _ _) (atJ o _ _ _) s (avoidChosenColor o as' bs' vs')
    have noA (v : Fin n) (mv : v ∈ L (.left k)) : v ≠ I.a := by
      intro e
      let x := put o I.a I.b v
      have sh : Short x :=
        shortAt x o.i o.k o.ik ((atI o _ _ _).trans (e.symm.trans (atK o _ _ _).symm))
      exact short ⟨x,listed o ma mb mv,sh,scoreBoth v (fun h => as' (e.symm.trans h))⟩
    have noB (v : Fin n) (mv : v ∈ L (.left k)) : v ≠ I.b := by
      intro e
      let x := put o I.a I.b v
      have sh : Short x :=
        shortAt x o.j o.k o.jk ((atJ o _ _ _).trans (e.symm.trans (atK o _ _ _).symm))
      exact short ⟨x,listed o ma mb mv,sh,scoreBoth v (fun h => bs' (e.symm.trans h))⟩
    obtain ⟨v0,v1,mv0,mv1,vs0,vs1,vne⟩ := avoidOne I.hL k (rightColor I s)
    obtain ⟨w,mw,wq,ws⟩ := avoidTwo I.hL I.j (rightColor I q) (rightColor I s)
    obtain ⟨u,mu,up,us⟩ := avoidTwo I.hL I.i (rightColor I p) (rightColor I s)
    let z0 := put o I.a I.b v0
    let z1 := put o I.a I.b v1
    let zb := put o u I.b v0
    let y0 := put o I.a w v0
    let y1 := put o I.a w v1
    have lz0 : ListedLeft L z0 := listed o ma mb mv0
    have lz1 : ListedLeft L z1 := listed o ma mb mv1
    have lzb : ListedLeft L zb := listed o mu mb mv0
    have ly0 : ListedLeft L y0 := listed o ma mw mv0
    have ly1 : ListedLeft L y1 := listed o ma mw mv1
    have qz0 : Qualifies z0 D r := scoreBoth v0 vs0
    have qz1 : Qualifies z1 D r := scoreBoth v1 vs1
    have qbFree : ¬ Uses zb (rightColor I p) :=
      avoidChosenColor o up bp (fun h => noA v0 mv0 (h.trans pa))
    have qzb : Qualifies zb D r :=
      oneLeftTwo I zb I.j I.hj (atJ o _ _ _) p s ps qbFree (avoidChosenColor o us bs' vs0)
    have qy (v : Fin n) (mv : v ∈ L (.left k)) (vs' : v ≠ rightColor I s) :
        Qualifies (put o I.a w v) D r :=
      oneLeftTwo I _ I.i I.hi (atI o _ _ _) q s qs
        (avoidChosenColor o aq wq (fun h => noB v mv (h.trans qb))) (avoidChosenColor o as' ws vs')
    have qy0 : Qualifies y0 D r := qy v0 mv0 vs0
    have qy1 : Qualifies y1 D r := qy v1 mv1 vs1
    have zbNoA : ¬ Uses zb I.a := by
      intro h
      apply qbFree
      rw [pa]
      exact h
    have dz : ¬ Same z0 z1 := fun e =>
      vne (lastDetermines o (noA v0 mv0) (noB v0 mv0) e)
    have dzb0 : ¬ Same z0 zb := fun e => zbNoA ((e I.a).mp ⟨o.i,atI o _ _ _⟩)
    have dzb1 : ¬ Same z1 zb := fun e => zbNoA ((e I.a).mp ⟨o.i,atI o _ _ _⟩)
    have dy : ¬ Same y0 y1 := fun e =>
      vne (lastNoShort o (ns y0 ly0 qy0) e)
    let xs := tab3 z0 z1 zb
    let ys := pair y0 y1
    have gx : ∀ i, ListedLeft L (xs i) ∧ Qualifies (xs i) D r :=
      all3 (P := fun i => ListedLeft L (xs i) ∧ Qualifies (xs i) D r)
        ⟨lz0,qz0⟩ ⟨lz1,qz1⟩ ⟨lzb,qzb⟩
    have gy (i : Bool) : ListedLeft L (ys i) ∧ Qualifies (ys i) D r := by
      cases i
      · exact ⟨ly0,qy0⟩
      · exact ⟨ly1,qy1⟩
    have sx : ∀ i j, Same (xs i) (xs j) → i = j := by
      refine all3 ?_ ?_ ?_
      all_goals refine all3 ?_ ?_ ?_
      all_goals
        intro e
        first
        | rfl
        | exact (dz e).elim
        | exact (dz (fun c => (e c).symm)).elim
        | exact (dzb0 e).elim
        | exact (dzb0 (fun c => (e c).symm)).elim
        | exact (dzb1 e).elim
        | exact (dzb1 (fun c => (e c).symm)).elim
    have sy (i j : Bool) (e : Same (ys i) (ys j)) : i = j := by
      cases i <;> cases j
      · rfl
      · exact (dy e).elim
      · exact (dy (fun c => (e c).symm)).elim
      · rfl
    have hasB : ∀ i, Uses (xs i) I.b :=
      all3 (P := fun i => Uses (xs i) I.b)
        ⟨o.j,atJ o _ _ _⟩ ⟨o.j,atJ o _ _ _⟩ ⟨o.j,atJ o _ _ _⟩
    have notB (i : Bool) : ¬ Uses (ys i) I.b := by
      have wb : w ≠ I.b := fun e => wq (e.trans qb.symm)
      cases i
      · exact avoidChosenColor o ab wb (noB v0 mv0)
      · exact avoidChosenColor o ab wb (noB v1 mv1)
    exact pack32 xs ys gx gy sx sy (fun i j e => notB j ((e I.b).mp (hasB i)))

/-- All 111 configurations, without any hypothesis on the two left colors. -/
theorem distinctRight111 {n : Nat} {L : ListAssignment (Fin n)} {D : List Vertex}
    {r : Request (Fin n) D} (I : Instance L D r) (distinct : DistinctRight I) :
    Certificate L D r := by
  classical
  by_cases eq : I.a = I.b
  · refine FlexK34.FiveTwoThree.distinctRightEqualLeft I ?_ eq
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (distinct 0 2 e)
  · by_cases ha : InRight I I.a
    · by_cases hb : InRight I I.b
      · exact bothInside I distinct eq ha hb
      · exact atLeastOneOutside I distinct eq (Or.inr hb)
    · exact atLeastOneOutside I distinct eq (Or.inl ha)

end FlexK34.FiveTwoThreeDistinct
