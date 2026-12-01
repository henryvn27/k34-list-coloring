import FlexK34OddSmall

/-! Unchecked private source for the final two total-three splits. -/
namespace FlexK34.OddLeft

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

private theorem all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  exact Fin.cases h2 (fun z => Fin.elim0 z) k

private theorem all5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  refine Fin.cases h2 (fun l => ?_) k
  refine Fin.cases h3 (fun m => ?_) l
  exact Fin.cases h4 (fun z => Fin.elim0 z) m

private theorem collide {n : Nat} (x : Choice n) :
    ∀ i j : Fin 3, i ≠ j → x i = x j → Short x := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals
    intro hn he
    first
    | exact (hn rfl).elim
    | exact Or.inl he
    | exact Or.inl he.symm
    | exact Or.inr (Or.inl he)
    | exact Or.inr (Or.inl he.symm)
    | exact Or.inr (Or.inr he)
    | exact Or.inr (Or.inr he.symm)

private theorem finCover : ∀ i j k t : Fin 3,
    i ≠ j → i ≠ k → j ≠ k → t = i ∨ t = j ∨ t = k := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals decide

private theorem thirdRow : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by
  refine all3 ?_ ?_ ?_
  · refine all3 ?_ ?_ ?_
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨2, by decide, by decide⟩
    · intro _; exact ⟨1, by decide, by decide⟩
  · refine all3 ?_ ?_ ?_
    · intro _; exact ⟨2, by decide, by decide⟩
    · intro h; exact (h rfl).elim
    · intro _; exact ⟨0, by decide, by decide⟩
  · refine all3 ?_ ?_ ?_
    · intro _; exact ⟨1, by decide, by decide⟩
    · intro _; exact ⟨0, by decide, by decide⟩
    · intro h; exact (h rfl).elim

private structure Rows where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

private def put {n : Nat} (o : Rows) (a b c : Fin n) : Choice n :=
  fun t => if t = o.i then a else if t = o.j then b else c

private theorem putI {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.i = a := by
  simp [put]

private theorem putJ {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.j = b := by
  simp [put, Ne.symm o.ij]

private theorem putK {n : Nat} (o : Rows) (a b c : Fin n) : put o a b c o.k = c := by
  simp [put, Ne.symm o.ik, Ne.symm o.jk]

private theorem listedPut {n : Nat} {L : ListAssignment (Fin n)} (o : Rows)
    {a b c : Fin n} (ha : a ∈ L (.left o.i)) (hb : b ∈ L (.left o.j))
    (hc : c ∈ L (.left o.k)) : ListedLeft L (put o a b c) := by
  intro t
  rcases finCover o.i o.j o.k t o.ij o.ik o.jk with h | h | h
  · subst t; rw [putI]; exact ha
  · subst t; rw [putJ]; exact hb
  · subst t; rw [putK]; exact hc

private theorem usesPut {n : Nat} (o : Rows) (a b c d : Fin n) :
    Uses (put o a b c) d ↔ d = a ∨ d = b ∨ d = c := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h
    rcases finCover o.i o.j o.k t o.ij o.ik o.jk with h | h | h
    · subst t; exact Or.inl (ht.symm.trans (putI o a b c))
    · subst t; exact Or.inr (Or.inl (ht.symm.trans (putJ o a b c)))
    · subst t; exact Or.inr (Or.inr (ht.symm.trans (putK o a b c)))
  · intro h
    rcases h with ha | hb | hc
    · exact ⟨o.i,(putI o a b c).trans ha.symm⟩
    · exact ⟨o.j,(putJ o a b c).trans hb.symm⟩
    · exact ⟨o.k,(putK o a b c).trans hc.symm⟩

private theorem omitPut {n : Nat} (o : Rows) {a b c d : Fin n}
    (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) : ¬ Uses (put o a b c) d := by
  intro h
  rcases (usesPut o a b c d).mp h with e | e | e
  · exact ha e.symm
  · exact hb e.symm
  · exact hc e.symm

private def Same {n : Nat} (x y : Choice n) : Prop := ∀ c, Uses x c ↔ Uses y c

-- With two coordinates unchanged and a non-short starting choice, the
-- variable color identifies its palette among the choices in that family.
private theorem freeValue {n : Nat} {x y : Choice n} (free : Fin 3)
    (other : ∀ t, t ≠ free → x t = y t) (ns : ¬ Short x) (same : Same x y) :
    x free = y free := by
  obtain ⟨t,ht⟩ := (same (x free)).mp ⟨free,rfl⟩
  by_cases h : t = free
  · subst t
    exact ht.symm
  · exact (ns (collide x t free h ((other t h).trans ht))).elim

private theorem sepI {n : Nat} (o : Rows) {a a' b c : Fin n}
    (ns : ¬ Short (put o a b c)) (s : Same (put o a b c) (put o a' b c)) : a = a' := by
  have h := freeValue o.i (fun t ht => by simp [put,ht]) ns s
  simpa only [putI] using h

private theorem sepJ {n : Nat} (o : Rows) {a b b' c : Fin n}
    (ns : ¬ Short (put o a b c)) (s : Same (put o a b c) (put o a b' c)) : b = b' := by
  have h := freeValue o.j (fun t ht => by simp [put,ht]) ns s
  simpa only [putJ] using h

private theorem sepK {n : Nat} (o : Rows) {a b c c' : Fin n}
    (ns : ¬ Short (put o a b c)) (s : Same (put o a b c) (put o a b c')) : c = c' := by
  have other (t : Fin 3) (ht : t ≠ o.k) : put o a b c t = put o a b c' t := by
    rcases finCover o.i o.j o.k t o.ij o.ik o.jk with h | h | h
    · subst t; simp only [putI]
    · subst t; simp only [putJ]
    · exact (ht h).elim
  have h := freeValue o.k other ns s
  simpa only [putK] using h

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
            have bad : Nat.succ tail.length = 0 :=
              Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hl))
            cases bad
  obtain ⟨a,b,c,he⟩ := shape
  subst l
  obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
  have ma : a ∈ [a,b,c] := List.mem_cons.mpr (Or.inl rfl)
  have mb : b ∈ [a,b,c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mc : c ∈ [a,b,c] := List.mem_cons.mpr
    (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  refine ⟨a,b,c,ma,mb,mc, ?_, ?_, ?_⟩
  · intro h
    exact ha (List.mem_cons.mpr (Or.inl h))
  · intro h
    exact ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
  · intro h
    exact (List.nodup_cons.mp ht).1 (List.mem_cons.mpr (Or.inl h))

private theorem avoidOne {n : Nat} (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = 3)
    (d : Fin n) : ∃ u v, u ∈ l ∧ v ∈ l ∧ u ≠ d ∧ v ≠ d ∧ u ≠ v := by
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := entries l hn hl
  by_cases ha : a = d
  · exact ⟨b,c,mb,mc,fun h => ab (ha.trans h.symm),fun h => ac (ha.trans h.symm),bc⟩
  · by_cases hb : b = d
    · exact ⟨a,c,ma,mc,ha,fun h => bc (hb.trans h.symm),ac⟩
    · exact ⟨a,b,ma,mb,ha,hb,ab⟩

private theorem avoidTwo {n : Nat} (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = 3)
    (d e : Fin n) : ∃ u, u ∈ l ∧ u ≠ d ∧ u ≠ e := by
  obtain ⟨u,v,mu,mv,hu,hv,uv⟩ := avoidOne l hn hl d
  by_cases h : u = e
  · exact ⟨v,mv,hv,fun he => uv (h.trans he.symm)⟩
  · exact ⟨u,mu,hu,h⟩

private def triple {n : Nat} (a b c : Fin n) (i : Fin 3) : Fin n :=
  if i = 0 then a else if i = 1 then b else c

private theorem tripleInj {n : Nat} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ∀ i j, triple a b c i = triple a b c j → i = j := by
  have d10 : (1 : Fin 3) ≠ 0 := by decide
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals simp [triple,d10,d20,d21,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

private theorem tripleListed {n : Nat} {l : List (Fin n)} {a b c : Fin n}
    (ma : a ∈ l) (mb : b ∈ l) (mc : c ∈ l) : ∀ i, triple a b c i ∈ l :=
  all3 ma mb mc

private def pair {n : Nat} (a b : Fin n) : Bool → Fin n
  | false => a
  | true => b

private theorem pairInj {n : Nat} {a b : Fin n} (ab : a ≠ b) :
    ∀ i j, pair a b i = pair a b j → i = j := by
  intro i j
  cases i <;> cases j <;> simp [pair,ab,Ne.symm ab]

private theorem pairListed {n : Nat} {l : List (Fin n)} {a b : Fin n}
    (ma : a ∈ l) (mb : b ∈ l) : ∀ i, pair a b i ∈ l := by
  intro i
  cases i
  · exact ma
  · exact mb

private theorem pairAvoids {n : Nat} {a b c : Fin n}
    (ha : a ≠ c) (hb : b ≠ c) : ∀ i, pair a b i ≠ c := by
  intro i
  cases i
  · exact ha
  · exact hb

private abbrev Late (m : Fin 5) : Prop := m = 3 ∨ m = 4
private def earlyKey (m : Fin 5) : Fin 3 := if m = 0 then 0 else if m = 1 then 1 else 2
private def lateKey (m : Fin 5) : Bool := decide (m = 4)

private theorem earlyKeys : ∀ m k : Fin 5, ¬ Late m → ¬ Late k →
    earlyKey m = earlyKey k → m = k := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem lateKeys : ∀ m k : Fin 5, Late m → Late k →
    lateKey m = lateKey k → m = k := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem threePlusTwo {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D}
    (x : Fin 3 → Choice n) (y : Bool → Choice n)
    (gx : ∀ m, ListedLeft L (x m) ∧ Qualifies (x m) D r)
    (gy : ∀ m, ListedLeft L (y m) ∧ Qualifies (y m) D r)
    (sx : ∀ i j, Same (x i) (x j) → i = j)
    (sy : ∀ i j, Same (y i) (y j) → i = j)
    (apart : ∀ i j, ¬ Same (x i) (y j)) : Certificate L D r := by
  let z : Fin 5 → Choice n := fun m => if Late m then y (lateKey m) else x (earlyKey m)
  have yz (m : Fin 5) (hm : Late m) : z m = y (lateKey m) := by simp only [z,if_pos hm]
  have xz (m : Fin 5) (hm : ¬ Late m) : z m = x (earlyKey m) := by simp only [z,if_neg hm]
  have good (m : Fin 5) : ListedLeft L (z m) ∧ Qualifies (z m) D r := by
    by_cases h : Late m
    · rw [yz m h]; exact gy _
    · rw [xz m h]; exact gx _
  refine Or.inr ⟨z, ?_, fun m => (good m).1, fun m => (good m).2⟩
  intro m k hs
  change Same (z m) (z k) at hs
  by_cases hm : Late m
  · by_cases hk : Late k
    · rw [yz m hm,yz k hk] at hs
      exact lateKeys m k hm hk (sy _ _ hs)
    · rw [yz m hm,xz k hk] at hs
      exact (apart _ _ (fun c => (hs c).symm)).elim
  · by_cases hk : Late k
    · rw [xz m hm,yz k hk] at hs
      exact (apart _ _ hs).elim
    · rw [xz m hm,xz k hk] at hs
      exact earlyKeys m k hm hk (sx _ _ hs)

private theorem twoMatches {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 3) (a b : Vertex) (ne : a ≠ b)
    (ha : a ∈ D) (hb : b ∈ D)
    (pa : PotentialMatch x a (r ⟨a,ha⟩)) (pb : PotentialMatch x b (r ⟨b,hb⟩)) :
    Qualifies x D r := by
  have nd1 : ([b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.Pairwise.nil⟩
    intro h
    cases h
  have nd : ([a,b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,nd1⟩
    intro h
    rcases List.mem_cons.mp h with he | hn
    · exact ne he
    · cases hn
  refine ⟨[a,b],nd, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · subst v; exact ⟨ha,pa⟩
    · rcases List.mem_cons.mp ht with he | hn
      · subst v; exact ⟨hb,pb⟩
      · cases hn
  · rw [hD]
    exact (by decide : (3 : Nat) ≤ 2 * 2)

private theorem leftNe {i j : Fin 3} (h : i ≠ j) : Vertex.left i ≠ Vertex.left j := by
  intro e
  injection e with same
  exact h same

private theorem leftRightNe (i : Fin 3) (j : Fin 4) : Vertex.left i ≠ Vertex.right j := by
  intro h
  cases h

/-- Total three, (2,1). The three witnesses stay in the original domain. -/
theorem twoLeftOneRight {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hD : D.length = 3) (i j : Fin 3) (ij : i ≠ j) (p : Fin 4)
    (hi : Vertex.left i ∈ D) (hj : Vertex.left j ∈ D) (hp : Vertex.right p ∈ D) :
    Certificate L D r := by
  classical
  let a := r ⟨Vertex.left i,hi⟩
  let b := r ⟨Vertex.left j,hj⟩
  let c := r ⟨Vertex.right p,hp⟩
  have ma : a ∈ L (.left i) := hr ⟨Vertex.left i,hi⟩
  have mb : b ∈ L (.left j) := hr ⟨Vertex.left j,hj⟩
  have qBoth (x : Choice n) (ha : x i = a) (hb : x j = b) : Qualifies x D r :=
    twoMatches hD (.left i) (.left j) (leftNe ij) hi hj ha hb
  have qA (x : Choice n) (ha : x i = a) (hc : ¬ Uses x c) : Qualifies x D r :=
    twoMatches hD (.left i) (.right p) (leftRightNe i p) hi hp ha hc
  have qB (x : Choice n) (hb : x j = b) (hc : ¬ Uses x c) : Qualifies x D r :=
    twoMatches hD (.left j) (.right p) (leftRightNe j p) hj hp hb hc
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (l : ListedLeft L x) (q : Qualifies x D r) : ¬ Short x :=
      fun h => short ⟨x,l,h,q⟩
    obtain ⟨k,ik,jk⟩ := thirdRow i j ij
    let o : Rows := ⟨i,j,k,ij,ik,jk⟩
    obtain ⟨z0,z1,z2,m0,m1,m2,n01,n02,n12⟩ :=
      entries (L (.left k)) (hL (.left k)).1 (hL (.left k)).2
    let x (v : Fin 3) := put o a b (triple z0 z1 z2 v)
    have gx (v : Fin 3) : ListedLeft L (x v) ∧ Qualifies (x v) D r :=
      ⟨listedPut o ma mb (tripleListed m0 m1 m2 v),qBoth (x v) (putI o _ _ _) (putJ o _ _ _)⟩
    have sx (u v : Fin 3) (e : Same (x u) (x v)) : u = v :=
      tripleInj n01 n02 n12 u v (sepK o (ns _ (gx u).1 (gx u).2) e)
    have ab : a ≠ b := by
      intro e
      exact ns (x 0) (gx 0).1 (gx 0).2
        (collide (x 0) i j ij ((putI o _ _ _).trans (e.trans (putJ o _ _ _).symm)))
    have restNotB (z : Fin n) (mz : z ∈ L (.left k)) : z ≠ b := by
      intro e
      let u := put o a b z
      exact ns u (listedPut o ma mb mz) (qBoth u (putI o _ _ _) (putJ o _ _ _))
        (collide u j k jk ((putJ o _ _ _).trans (e.symm.trans (putK o _ _ _).symm)))
    by_cases ca : c = a
    · obtain ⟨v0,v1,mv0,mv1,nv0,nv1,nv⟩ :=
        avoidOne (L (.left i)) (hL (.left i)).1 (hL (.left i)).2 c
      obtain ⟨z,mz,nz,_⟩ := avoidTwo (L (.left k)) (hL (.left k)).1 (hL (.left k)).2 c c
      let y (t : Bool) := put o (pair v0 v1 t) b z
      have miss (t : Bool) : ¬ Uses (y t) c :=
        omitPut o (pairAvoids nv0 nv1 t) (fun e => ab (ca.symm.trans e.symm)) nz
      have gy (t : Bool) : ListedLeft L (y t) ∧ Qualifies (y t) D r :=
        ⟨listedPut o (pairListed mv0 mv1 t) mb mz,qB (y t) (putJ o _ _ _) (miss t)⟩
      apply threePlusTwo x y gx gy sx
      · intro t u e
        exact pairInj nv t u (sepI o (ns _ (gy t).1 (gy t).2) e)
      · intro t u e
        exact miss u ((e c).mp ⟨i,(putI o _ _ _).trans ca.symm⟩)
    · by_cases cb : c = b
      · obtain ⟨v0,v1,mv0,mv1,nv0,nv1,nv⟩ :=
          avoidOne (L (.left j)) (hL (.left j)).1 (hL (.left j)).2 c
        obtain ⟨z,mz,nz,_⟩ := avoidTwo (L (.left k)) (hL (.left k)).1 (hL (.left k)).2 c c
        let y (t : Bool) := put o a (pair v0 v1 t) z
        have miss (t : Bool) : ¬ Uses (y t) c :=
          omitPut o (fun e => ab (e.trans cb)) (pairAvoids nv0 nv1 t) nz
        have gy (t : Bool) : ListedLeft L (y t) ∧ Qualifies (y t) D r :=
          ⟨listedPut o ma (pairListed mv0 mv1 t) mz,qA (y t) (putI o _ _ _) (miss t)⟩
        apply threePlusTwo x y gx gy sx
        · intro t u e
          exact pairInj nv t u (sepJ o (ns _ (gy t).1 (gy t).2) e)
        · intro t u e
          exact miss u ((e c).mp ⟨j,(putJ o _ _ _).trans cb.symm⟩)
      · obtain ⟨v,mv,vb,vc⟩ := avoidTwo (L (.left j)) (hL (.left j)).1 (hL (.left j)).2 b c
        obtain ⟨u0,u1,mu0,mu1,nu0,nu1,nu⟩ :=
          avoidOne (L (.left k)) (hL (.left k)).1 (hL (.left k)).2 c
        let y (t : Bool) := put o a v (pair u0 u1 t)
        have missC (t : Bool) : ¬ Uses (y t) c :=
          omitPut o (Ne.symm ca) vc (pairAvoids nu0 nu1 t)
        have missB (t : Bool) : ¬ Uses (y t) b :=
          omitPut o ab vb (restNotB _ (pairListed mu0 mu1 t))
        have gy (t : Bool) : ListedLeft L (y t) ∧ Qualifies (y t) D r :=
          ⟨listedPut o ma mv (pairListed mu0 mu1 t),qA (y t) (putI o _ _ _) (missC t)⟩
        apply threePlusTwo x y gx gy sx
        · intro t u e
          exact pairInj nu t u (sepK o (ns _ (gy t).1 (gy t).2) e)
        · intro t u e
          exact missB u ((e b).mp ⟨j,putJ o _ _ _⟩)

/-- Total three, (3,0): all three distinct left vertices request. -/
theorem threeLeft {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hD : D.length = 3)
    (h0 : Vertex.left 0 ∈ D) (h1 : Vertex.left 1 ∈ D) (h2 : Vertex.left 2 ∈ D) :
    Certificate L D r := by
  classical
  let o : Rows := ⟨0,1,2,by decide,by decide,by decide⟩
  let a := r ⟨Vertex.left 0,h0⟩
  let b := r ⟨Vertex.left 1,h1⟩
  let c := r ⟨Vertex.left 2,h2⟩
  have ma : a ∈ L (.left 0) := hr ⟨Vertex.left 0,h0⟩
  have mb : b ∈ L (.left 1) := hr ⟨Vertex.left 1,h1⟩
  have mc : c ∈ L (.left 2) := hr ⟨Vertex.left 2,h2⟩
  have qI (z : Fin n) : Qualifies (put o z b c) D r :=
    twoMatches hD (.left 1) (.left 2) (leftNe (by decide)) h1 h2 (putJ o _ _ _) (putK o _ _ _)
  have qJ (z : Fin n) : Qualifies (put o a z c) D r :=
    twoMatches hD (.left 0) (.left 2) (leftNe (by decide)) h0 h2 (putI o _ _ _) (putK o _ _ _)
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have ns (x : Choice n) (l : ListedLeft L x) (q : Qualifies x D r) : ¬ Short x :=
      fun h => short ⟨x,l,h,q⟩
    have baseNS : ¬ Short (put o a b c) := ns _ (listedPut o ma mb mc) (qI a)
    have ab : a ≠ b := by
      intro e
      exact baseNS (collide _ o.i o.j o.ij ((putI o _ _ _).trans (e.trans (putJ o _ _ _).symm)))
    have cb : c ≠ b := by
      intro e
      exact baseNS (collide _ o.k o.j (Ne.symm o.jk)
        ((putK o _ _ _).trans (e.trans (putJ o _ _ _).symm)))
    obtain ⟨u0,u1,u2,m0,m1,m2,n01,n02,n12⟩ :=
      entries (L (.left 0)) (hL (.left 0)).1 (hL (.left 0)).2
    obtain ⟨v0,v1,mv0,mv1,nv0,nv1,nv⟩ :=
      avoidOne (L (.left 1)) (hL (.left 1)).1 (hL (.left 1)).2 b
    let x (t : Fin 3) := put o (triple u0 u1 u2 t) b c
    let y (t : Bool) := put o a (pair v0 v1 t) c
    have gx (t : Fin 3) : ListedLeft L (x t) ∧ Qualifies (x t) D r :=
      ⟨listedPut o (tripleListed m0 m1 m2 t) mb mc,qI _⟩
    have gy (t : Bool) : ListedLeft L (y t) ∧ Qualifies (y t) D r :=
      ⟨listedPut o ma (pairListed mv0 mv1 t) mc,qJ _⟩
    apply threePlusTwo x y gx gy
    · intro t u e
      exact tripleInj n01 n02 n12 t u (sepI o (ns _ (gx t).1 (gx t).2) e)
    · intro t u e
      exact pairInj nv t u (sepJ o (ns _ (gy t).1 (gy t).2) e)
    · intro t u e
      exact omitPut o ab (pairAvoids nv0 nv1 u) cb ((e b).mp ⟨o.j,putJ o _ _ _⟩)

end FlexK34.OddLeft
