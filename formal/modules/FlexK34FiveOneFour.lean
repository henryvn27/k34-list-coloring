import FlexK34OddDistinctRight

/-! Private unchecked certificate drafts for total five, split (1,4). -/
namespace FlexK34.FiveOneFour

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

private theorem headMem {a : Vertex} {l : List Vertex} : a ∈ a :: l :=
  List.mem_cons.mpr (Or.inl rfl)

private theorem tailMem {a b : Vertex} {l : List Vertex} (h : a ∈ l) : a ∈ b :: l :=
  List.mem_cons.mpr (Or.inr h)

private theorem onlyOne {v a : Vertex} (h : v ∈ [a]) : v = a := by
  rcases List.mem_cons.mp h with h | h
  · exact h
  · cases h

private theorem onlyThree {v a b c : Vertex} (h : v ∈ [a,b,c]) :
    v = a ∨ v = b ∨ v = c := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (onlyOne h))

private theorem distinctRight {i j : Fin 4} (hn : i ≠ j) :
    Vertex.right i ≠ Vertex.right j := by
  intro h
  injection h with he
  exact hn he

private theorem leftRight (i : Fin 3) (j : Fin 4) :
    Vertex.left i ≠ Vertex.right j := by
  intro h
  cases h

private theorem all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  exact Fin.cases h2 (fun z => Fin.elim0 z) k

-- Preserves the same left assignments and the same extensional separation.
private theorem rescore {n : Nat} {L : ListAssignment (Fin n)}
    {E D : List Vertex} {small : Request (Fin n) E} {r : Request (Fin n) D}
    (lift : ∀ x : Choice n, Qualifies x E small → Qualifies x D r)
    (cert : Certificate L E small) : Certificate L D r := by
  rcases cert with ⟨x,lx,sx,qx⟩ | ⟨xs,different,listed,qualified⟩
  · exact Or.inl ⟨x,lx,sx,lift x qx⟩
  · exact Or.inr ⟨xs,different,listed,fun m => lift (xs m) (qualified m)⟩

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
    rcases List.mem_cons.mp h with h | h
    · exact ab h
    · exact ac (onlyOne h)
  refine ⟨[a,b,c],three, ?_, ?_⟩
  · intro v hv
    rcases onlyThree hv with h | h | h
    · subst v; exact ⟨ha,pa⟩
    · subst v; exact ⟨hb,pb⟩
    · subst v; exact ⟨hc,pc⟩
  · rw [hD]
    exact (by decide : (5 : Nat) ≤ 2 * 3)

private theorem twoOfThree {a b c : Vertex} (P : Vertex → Prop)
    (S : List Vertex) (nd : S.Nodup) (count : 3 ≤ 2 * S.length)
    (hP : ∀ v, v ∈ S → v ∈ [a,b,c] ∧ P v) :
    (P a ∧ P b) ∨ (P a ∧ P c) ∨ (P b ∧ P c) := by
  cases S with
  | nil => exact ((by decide : ¬ ((3 : Nat) ≤ 2 * 0)) count).elim
  | cons u tail =>
    cases tail with
    | nil => exact ((by decide : ¬ ((3 : Nat) ≤ 2 * 1)) count).elim
    | cons v tail =>
      have ne : u ≠ v := by
        intro he
        exact (List.nodup_cons.mp nd).1
          (List.mem_cons.mpr (Or.inl he))
      obtain ⟨du,pu⟩ := hP u headMem
      obtain ⟨dv,pv⟩ := hP v (tailMem headMem)
      rcases onlyThree du with hu | hu | hu <;>
        rcases onlyThree dv with hv | hv | hv <;>
        subst u <;> subst v <;>
        first
        | exact (ne rfl).elim
        | exact Or.inl ⟨pu,pv⟩
        | exact Or.inl ⟨pv,pu⟩
        | exact Or.inr (Or.inl ⟨pu,pv⟩)
        | exact Or.inr (Or.inl ⟨pv,pu⟩)
        | exact Or.inr (Or.inr ⟨pu,pv⟩)
        | exact Or.inr (Or.inr ⟨pv,pu⟩)

private theorem singleRightBan {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (j : Fin 4) (hj : Vertex.right j ∈ D)
    (lift : ∀ x : Choice n, ¬ Uses x (r ⟨Vertex.right j,hj⟩) → Qualifies x D r) :
    Certificate L D r := by
  let E : List Vertex := [Vertex.right j]
  let small : Request (Fin n) E := fun _ => r ⟨Vertex.right j,hj⟩
  have cert : Certificate L E small := oneRight hL rfl j headMem
  refine rescore ?_ cert
  intro x hx
  obtain ⟨S,_,matchedRequests,count⟩ := hx
  cases S with
  | nil => exact ((by decide : ¬ ((1 : Nat) ≤ 2 * 0)) count).elim
  | cons u tail =>
    obtain ⟨mem,hm⟩ := matchedRequests u headMem
    have eq : u = Vertex.right j := onlyOne mem
    subst u
    exact lift x hm

/-- Both 4 and 31: three distinct requests share the banned right color. -/
theorem atLeastThreeSame {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (hD : D.length = 5) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : Vertex.right i ∈ D) (hj : Vertex.right j ∈ D) (hk : Vertex.right k ∈ D)
    (eij : r ⟨Vertex.right i,hi⟩ = r ⟨Vertex.right j,hj⟩)
    (eik : r ⟨Vertex.right i,hi⟩ = r ⟨Vertex.right k,hk⟩) :
    Certificate L D r := by
  apply singleRightBan hL i hi
  intro x avoid
  have bj : ¬ Uses x (r ⟨Vertex.right j,hj⟩) := by
    rw [← eij]
    exact avoid
  have bk : ¬ Uses x (r ⟨Vertex.right k,hk⟩) := by
    rw [← eik]
    exact avoid
  exact threeMatches hD (.right i) (.right j) (.right k)
    (distinctRight ij) (distinctRight ik) (distinctRight jk) hi hj hk avoid bj bk

/-- Pattern 22: use one representative of each double and the left request.
    Each right contribution in the smaller certificate lifts to its partner. -/
theorem doubles22 {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (hr : ValidRequest L D r) (hD : D.length = 5) (t : Fin 3)
    (i i' j j' : Fin 4) (ii' : i ≠ i') (jj' : j ≠ j') (ij : i ≠ j) (i'j : i' ≠ j)
    (ht : Vertex.left t ∈ D) (hi : Vertex.right i ∈ D) (hi' : Vertex.right i' ∈ D)
    (hj : Vertex.right j ∈ D) (hj' : Vertex.right j' ∈ D)
    (sameI : r ⟨Vertex.right i,hi⟩ = r ⟨Vertex.right i',hi'⟩)
    (sameJ : r ⟨Vertex.right j,hj⟩ = r ⟨Vertex.right j',hj'⟩)
    (diff : r ⟨Vertex.right i,hi⟩ ≠ r ⟨Vertex.right j,hj⟩) :
    Certificate L D r := by
  let a := Vertex.left t
  let b := Vertex.right i
  let c := Vertex.right j
  let E : List Vertex := [a,b,c]
  have embed (v : Vertex) (hv : v ∈ E) : v ∈ D := by
    rcases onlyThree hv with h | h | h
    · subst v; exact ht
    · subst v; exact hi
    · subst v; exact hj
  let small : Request (Fin n) E := fun v => r ⟨v.val,embed v.val v.property⟩
  have valid : ValidRequest L E small := fun v => hr ⟨v.val,embed v.val v.property⟩
  have cert : Certificate L E small :=
    FlexK34.OddDistinctRight.oneLeftTwoRightDistinct hL valid rfl t i j ij
      headMem (tailMem headMem) (tailMem (tailMem headMem)) diff
  refine rescore ?_ cert
  intro x hx
  obtain ⟨S,nd,matching,count⟩ := hx
  let P (v : Vertex) : Prop := ∃ hv : v ∈ D, PotentialMatch x v (r ⟨v,hv⟩)
  have liftS (v : Vertex) (hv : v ∈ S) : v ∈ [a,b,c] ∧ P v := by
    obtain ⟨hE,hm⟩ := matching v hv
    exact ⟨hE,embed v hE,hm⟩
  rcases twoOfThree P S nd count liftS with h | h | h
  · obtain ⟨⟨_,pa⟩,⟨_,pb⟩⟩ := h
    have pi' : ¬ Uses x (r ⟨Vertex.right i',hi'⟩) := by
      rw [← sameI]
      exact pb
    exact threeMatches hD a b (.right i') (leftRight t i) (leftRight t i')
      (distinctRight ii') ht hi hi' pa pb pi'
  · obtain ⟨⟨_,pa⟩,⟨_,pc⟩⟩ := h
    have pj' : ¬ Uses x (r ⟨Vertex.right j',hj'⟩) := by
      rw [← sameJ]
      exact pc
    exact threeMatches hD a c (.right j') (leftRight t j) (leftRight t j')
      (distinctRight jj') ht hj hj' pa pc pj'
  · obtain ⟨⟨_,pb⟩,⟨_,pc⟩⟩ := h
    have pi' : ¬ Uses x (r ⟨Vertex.right i',hi'⟩) := by
      rw [← sameI]
      exact pb
    exact threeMatches hD b (.right i') c (distinctRight ii') (distinctRight ij)
      (distinctRight i'j) hi hi' hj pb pi' pc

-- To avoid two colors on one list, reuse the short-palette lemma on
-- a constant list assignment. This auxiliary palette is only a proof of room.
private theorem avoidTwoOnRow {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i : Fin 3) (c d : Fin n) :
    ∃ z, z ∈ L (.left i) ∧ z ≠ c ∧ z ≠ d := by
  let localLists : ListAssignment (Fin n) := fun _ => L (.left i)
  let x : Choice n := fun j => if j = 0 then c else d
  have hs : Short x := Or.inr (Or.inr (show x 1 = x 2 from rfl))
  obtain ⟨z,hz,notUsed⟩ := shortHasRoom (L := localLists) (fun _ => hL (.left i)) hs 0
  refine ⟨z,hz, ?_, ?_⟩
  · intro he
    exact notUsed ⟨0,he.symm⟩
  · intro he
    exact notUsed ⟨1,he.symm⟩

private theorem shortAt {n : Nat} (x : Choice n) :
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

private theorem repeatOutsideTwo {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (i j : Fin 3) (ij : i ≠ j)
    (s c d : Fin n) (hi : s ∈ L (.left i)) (hj : s ∈ L (.left j))
    (sc : s ≠ c) (sd : s ≠ d) :
    ∃ x, ListedLeft L x ∧ Short x ∧ ¬ Uses x c ∧ ¬ Uses x d := by
  have row (k : Fin 3) :
      ∃ z, z ∈ L (.left k) ∧ z ≠ c ∧ z ≠ d ∧ ((k = i ∨ k = j) → z = s) := by
    by_cases h : k = i ∨ k = j
    · rcases h with h | h
      · subst k; exact ⟨s,hi,sc,sd,fun _ => rfl⟩
      · subst k; exact ⟨s,hj,sc,sd,fun _ => rfl⟩
    · obtain ⟨z,hz,nc,nd⟩ := avoidTwoOnRow hL k c d
      exact ⟨z,hz,nc,nd,fun hk => (h hk).elim⟩
  let x : Choice n := fun k => Classical.choose (row k)
  have good (k : Fin 3) :
      x k ∈ L (.left k) ∧ x k ≠ c ∧ x k ≠ d ∧ ((k = i ∨ k = j) → x k = s) :=
    Classical.choose_spec (row k)
  have hxi : x i = s := (good i).2.2.2 (Or.inl rfl)
  have hxj : x j = s := (good j).2.2.2 (Or.inr rfl)
  refine ⟨x,fun k => (good k).1,shortAt x i j ij (hxi.trans hxj.symm), ?_, ?_⟩
  · intro h
    obtain ⟨k,hk⟩ := h
    exact (good k).2.1 hk
  · intro h
    obtain ⟨k,hk⟩ := h
    exact (good k).2.2.1 hk

/-- Pattern 211, short arm when two rows meet after deleting the doubled color. -/
theorem doubleAndSingles211Overlap {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (hD : D.length = 5) (p q v w : Fin 4) (pq : p ≠ q)
    (pv : p ≠ v) (qv : q ≠ v) (pw : p ≠ w) (qw : q ≠ w)
    (hp : Vertex.right p ∈ D) (hq : Vertex.right q ∈ D)
    (hv : Vertex.right v ∈ D) (hw : Vertex.right w ∈ D)
    (same : r ⟨Vertex.right p,hp⟩ = r ⟨Vertex.right q,hq⟩)
    (singles : r ⟨Vertex.right v,hv⟩ ≠ r ⟨Vertex.right w,hw⟩)
    (i j : Fin 3) (ij : i ≠ j) (s : Fin n)
    (si : s ∈ L (.left i)) (sj : s ∈ L (.left j))
    (sc : s ≠ r ⟨Vertex.right p,hp⟩) :
    Certificate L D r := by
  have branch (t : Fin 4) (pt : p ≠ t) (qt : q ≠ t) (ht : Vertex.right t ∈ D)
      (st : s ≠ r ⟨Vertex.right t,ht⟩) : Certificate L D r := by
    obtain ⟨x,lx,sh,nc,nt⟩ := repeatOutsideTwo hL i j ij s
      (r ⟨Vertex.right p,hp⟩) (r ⟨Vertex.right t,ht⟩) si sj sc st
    have nq : ¬ Uses x (r ⟨Vertex.right q,hq⟩) := by rw [← same]; exact nc
    exact Or.inl ⟨x,lx,sh,threeMatches hD (.right p) (.right q) (.right t)
      (distinctRight pq) (distinctRight pt) (distinctRight qt) hp hq ht nc nq nt⟩
  by_cases h : s = r ⟨Vertex.right v,hv⟩
  · exact branch w pw qw hw (fun he => singles (h.symm.trans he))
  · exact branch v pv qv hv h

private theorem all5 {P : Fin 5 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) : ∀ i, P i := by
  intro i
  refine Fin.cases a (fun j => ?_) i
  refine Fin.cases b (fun k => ?_) j
  refine Fin.cases c (fun l => ?_) k
  refine Fin.cases d (fun m => ?_) l
  exact Fin.cases e (fun z => Fin.elim0 z) m

private theorem otherRows : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  refine all3 ?_ ?_ ?_
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

private def update {n : Nat} (x : Choice n) (i : Fin 3) (c : Fin n) : Choice n :=
  fun j => if j = i then c else x j

private theorem updateSpec {n : Nat} {P : Fin 3 → Fin n → Prop}
    {x : Choice n} (hx : ∀ i, P i (x i)) {j : Fin 3} {c : Fin n} (hc : P j c) :
    ∀ i, P i (update x j c i) := by
  intro i
  by_cases h : i = j
  · subst i; simpa [update] using hc
  · simpa [update,h] using hx i

private def cellA (m : Fin 5) : Bool := decide (m = 1 ∨ m = 3)
private def cellB (m : Fin 5) : Bool := decide (m = 2 ∨ m = 3)

private theorem cellKeys : ∀ m n : Fin 5, m ≠ 4 → n ≠ 4 →
    cellA m = cellA n → cellB m = cellB n → m = n := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private def binary {n : Nat} (a b : Fin n) : Bool → Fin n
  | false => a
  | true => b

private theorem binaryInj {n : Nat} {a b : Fin n} (ab : a ≠ b) (u v : Bool)
    (h : binary a b u = binary a b v) : u = v := by
  cases u <;> cases v <;> simp_all [binary,Ne.symm ab]

-- Residual rows are disjoint, so extensional equality determines coordinates.
private theorem residualCoords {n : Nat} {L : ListAssignment (Fin n)} {c : Fin n}
    (disjoint : ∀ i j : Fin 3, i ≠ j → ∀ s, s ∈ L (.left i) → s ∈ L (.left j) → s ≠ c → False)
    {x y : Choice n} (lx : ListedLeft L x) (ly : ListedLeft L y) (nx : ¬ Uses x c)
    (same : ∀ t, Uses x t ↔ Uses y t) (i : Fin 3) : x i = y i := by
  obtain ⟨j,hj⟩ := (same (x i)).mp ⟨i,rfl⟩
  by_cases h : i = j
  · subst j
    exact hj.symm
  · have both : x i ∈ L (.left j) := by rw [← hj]; exact ly j
    exact (disjoint i j h (x i) (lx i) both (fun he => nx ⟨i,he⟩)).elim

private theorem residualRectangle {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (c d : Fin n)
    (disjoint : ∀ i j : Fin 3, i ≠ j → ∀ s, s ∈ L (.left i) → s ∈ L (.left j) → s ≠ c → False)
    (qualD : ∀ x : Choice n, ¬ Uses x c → ¬ Uses x d → Qualifies x D r)
    (i : Fin 3) (extra : Choice n) (le : ListedLeft L extra)
    (qe : Qualifies extra D r)
    (safe : ∃ b, b ∈ L (.left i) ∧ b ≠ c ∧ b ≠ d ∧ b ≠ extra i)
    (elsewhere : ∀ j, j ≠ i → d ∉ L (.left j)) :
    Certificate L D r := by
  classical
  obtain ⟨j,k,ji,ki,jk⟩ := otherRows i
  obtain ⟨a,ma,ac,ad,ae⟩ := safe
  have options (t : Fin 3) :
      ∃ u v, u ∈ L (.left t) ∧ v ∈ L (.left t) ∧ u ≠ c ∧ v ≠ c ∧ u ≠ v := by
    obtain ⟨u,mu,uc,_⟩ := avoidTwoOnRow hL t c c
    obtain ⟨v,mv,vc,vu⟩ := avoidTwoOnRow hL t c u
    exact ⟨u,v,mu,mv,uc,vc,Ne.symm vu⟩
  obtain ⟨j0,j1,mj0,mj1,nj0,nj1,jne⟩ := options j
  obtain ⟨k0,k1,mk0,mk1,nk0,nk1,kne⟩ := options k
  let P (t : Fin 3) (z : Fin n) := z ∈ L (.left t) ∧ z ≠ c ∧ z ≠ d
  have row (t : Fin 3) : ∃ z, P t z := avoidTwoOnRow hL t c d
  let seed : Choice n := fun t => Classical.choose (row t)
  have seedGood (t : Fin 3) : P t (seed t) := Classical.choose_spec (row t)
  have jp (u : Bool) : P j (binary j0 j1 u) := by
    have mk (z : Fin n) (hz : z ∈ L (.left j)) (hc : z ≠ c) : P j z := by
      refine ⟨hz,hc, ?_⟩
      intro h
      apply elsewhere j ji
      rw [← h]
      exact hz
    cases u
    · exact mk j0 mj0 nj0
    · exact mk j1 mj1 nj1
  have kp (v : Bool) : P k (binary k0 k1 v) := by
    have mk (z : Fin n) (hz : z ∈ L (.left k)) (hc : z ≠ c) : P k z := by
      refine ⟨hz,hc, ?_⟩
      intro h
      apply elsewhere k ki
      rw [← h]
      exact hz
    cases v
    · exact mk k0 mk0 nk0
    · exact mk k1 mk1 nk1
  let core := fun u v => update (update (update seed i a) j (binary j0 j1 u)) k (binary k0 k1 v)
  have coreGood (u v : Bool) (t : Fin 3) : P t (core u v t) :=
    updateSpec (updateSpec (updateSpec seedGood (show P i a from ⟨ma,ac,ad⟩)) (jp u)) (kp v) t
  have listed (u v : Bool) : ListedLeft L (core u v) := fun t => (coreGood u v t).1
  have missesC (u v : Bool) : ¬ Uses (core u v) c :=
    fun ⟨t,h⟩ => (coreGood u v t).2.1 h
  have missesD (u v : Bool) : ¬ Uses (core u v) d :=
    fun ⟨t,h⟩ => (coreGood u v t).2.2 h
  have atI (u v : Bool) : core u v i = a := by simp [core,update,Ne.symm ji,Ne.symm ki]
  have atJ (u v : Bool) : core u v j = binary j0 j1 u := by simp [core,update,jk]
  have atK (u v : Bool) : core u v k = binary k0 k1 v := by simp [core,update]
  let xs : Fin 5 → Choice n := fun m => if m = 4 then extra else core (cellA m) (cellB m)
  have xExtra (m : Fin 5) (hm : m = 4) : xs m = extra := by simp [xs,hm]
  have xCore (m : Fin 5) (hm : m ≠ 4) : xs m = core (cellA m) (cellB m) := by simp [xs,hm]
  have allGood (m : Fin 5) : ListedLeft L (xs m) ∧ Qualifies (xs m) D r := by
    by_cases hm : m = 4
    · rw [xExtra m hm]
      exact ⟨le,qe⟩
    · rw [xCore m hm]
      exact ⟨listed _ _, qualD _ (missesC _ _) (missesD _ _)⟩
  have noSame (u v : Bool) (same : ∀ t, Uses (core u v) t ↔ Uses extra t) : False :=
    ae ((atI u v).symm.trans (residualCoords disjoint (listed u v) le (missesC u v) same i))
  refine Or.inr ⟨xs, ?_, fun m => (allGood m).1, fun m => (allGood m).2⟩
  intro m n same
  by_cases hm : m = 4
  · by_cases hn : n = 4
    · exact hm.trans hn.symm
    · rw [xExtra m hm,xCore n hn] at same
      exact (noSame _ _ (fun t => (same t).symm)).elim
  · by_cases hn : n = 4
    · rw [xCore m hm,xExtra n hn] at same
      exact (noSame _ _ same).elim
    · rw [xCore m hm,xCore n hn] at same
      have eq := residualCoords disjoint (listed (cellA m) (cellB m)) (listed (cellA n) (cellB n))
        (missesC (cellA m) (cellB m)) same
      apply cellKeys m n hm hn
      · exact binaryInj jne _ _
          ((atJ _ _).symm.trans ((eq j).trans (atJ _ _)))
      · exact binaryInj kne _ _
          ((atK _ _).symm.trans ((eq k).trans (atK _ _)))

/-- Pattern 211 in full: handle residual overlap, otherwise use four
    choices excluding one singleton and a fifth distinguished by its row. -/
theorem doubleAndSingles211 {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (hL : ThreeElementLists L)
    (hD : D.length = 5) (p q v w : Fin 4) (pq : p ≠ q)
    (pv : p ≠ v) (qv : q ≠ v) (pw : p ≠ w) (qw : q ≠ w)
    (hp : Vertex.right p ∈ D) (hq : Vertex.right q ∈ D)
    (hv : Vertex.right v ∈ D) (hw : Vertex.right w ∈ D)
    (same : r ⟨Vertex.right p,hp⟩ = r ⟨Vertex.right q,hq⟩)
    (vd : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right v,hv⟩)
    (wd : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right w,hw⟩)
    (singles : r ⟨Vertex.right v,hv⟩ ≠ r ⟨Vertex.right w,hw⟩) :
    Certificate L D r := by
  classical
  let c := r ⟨Vertex.right p,hp⟩
  let d := r ⟨Vertex.right v,hv⟩
  let e := r ⟨Vertex.right w,hw⟩
  have qd (x : Choice n) (nc : ¬ Uses x c) (nd : ¬ Uses x d) : Qualifies x D r := by
    have nq : ¬ Uses x (r ⟨Vertex.right q,hq⟩) := by rw [← same]; exact nc
    exact threeMatches hD (.right p) (.right q) (.right v)
      (distinctRight pq) (distinctRight pv) (distinctRight qv) hp hq hv nc nq nd
  have qe (x : Choice n) (nc : ¬ Uses x c) (ne : ¬ Uses x e) : Qualifies x D r := by
    have nq : ¬ Uses x (r ⟨Vertex.right q,hq⟩) := by rw [← same]; exact nc
    exact threeMatches hD (.right p) (.right q) (.right w)
      (distinctRight pq) (distinctRight pw) (distinctRight qw) hp hq hw nc nq ne
  by_cases overlap : ∃ i j : Fin 3, ∃ s, i ≠ j ∧ s ∈ L (.left i) ∧ s ∈ L (.left j) ∧ s ≠ c
  · obtain ⟨i,j,s,ij,si,sj,sc⟩ := overlap
    exact doubleAndSingles211Overlap hL hD p q v w pq pv qv pw qw hp hq hv hw
      same singles i j ij s si sj sc
  · have disjoint (i j : Fin 3) (ij : i ≠ j) (s : Fin n)
        (si : s ∈ L (.left i)) (sj : s ∈ L (.left j)) (sc : s ≠ c) : False :=
      overlap ⟨i,j,s,ij,si,sj,sc⟩
    by_cases occurs : ∃ i : Fin 3, d ∈ L (.left i)
    · obtain ⟨i,di⟩ := occurs
      have other (j : Fin 3) (ji : j ≠ i) : d ∉ L (.left j) :=
        fun dj => disjoint j i ji d dj di (Ne.symm vd)
      have spare (j : Fin 3) : ∃ z, z ∈ L (.left j) ∧ z ≠ c ∧ z ≠ e :=
        avoidTwoOnRow hL j c e
      let seed : Choice n := fun j => Classical.choose (spare j)
      have sd (j : Fin 3) : seed j ∈ L (.left j) ∧ seed j ≠ c ∧ seed j ≠ e :=
        Classical.choose_spec (spare j)
      let extra := update seed i d
      have spec (j : Fin 3) : extra j ∈ L (.left j) ∧ extra j ≠ c ∧ extra j ≠ e :=
        updateSpec (P := fun t z => z ∈ L (.left t) ∧ z ≠ c ∧ z ≠ e) sd
          ⟨di,Ne.symm vd,singles⟩ j
      have nc : ¬ Uses extra c := fun ⟨j,h⟩ => (spec j).2.1 h
      have ne : ¬ Uses extra e := fun ⟨j,h⟩ => (spec j).2.2 h
      obtain ⟨a,ma,ac,ad⟩ := avoidTwoOnRow hL i c d
      refine residualRectangle hL c d disjoint qd i extra (fun j => (spec j).1)
        (qe extra nc ne) ⟨a,ma,ac,ad, ?_⟩ other
      simpa [extra,update] using ad
    · have other (j : Fin 3) : d ∉ L (.left j) := fun dj => occurs ⟨j,dj⟩
      have spare (j : Fin 3) : ∃ z, z ∈ L (.left j) ∧ z ≠ c ∧ z ≠ d :=
        avoidTwoOnRow hL j c d
      let extra : Choice n := fun j => Classical.choose (spare j)
      have spec (j : Fin 3) : extra j ∈ L (.left j) ∧ extra j ≠ c ∧ extra j ≠ d :=
        Classical.choose_spec (spare j)
      have nc : ¬ Uses extra c := fun ⟨j,h⟩ => (spec j).2.1 h
      have nd : ¬ Uses extra d := fun ⟨j,h⟩ => (spec j).2.2 h
      obtain ⟨a,ma,ac,ae⟩ := avoidTwoOnRow hL 0 c (extra 0)
      have ad : a ≠ d := by
        intro h
        apply other 0
        rw [← h]
        exact ma
      exact residualRectangle hL c d disjoint qd 0 extra (fun j => (spec j).1)
        (qd extra nc nd) ⟨a,ma,ac,ad,ae⟩ (fun j _ => other j)

end FlexK34.FiveOneFour
