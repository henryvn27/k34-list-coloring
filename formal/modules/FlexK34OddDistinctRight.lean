import FlexK34OddSmall

/-! Private, unchecked total-three case candidates; not elaborated or executed. -/
namespace FlexK34.OddDistinctRight

open FlexK34 FlexK34.LeftPalette FlexK34.OddSmall

private theorem all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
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

private theorem collision {n : Nat} (x : Choice n) :
    ∀ i j : Fin 3, i ≠ j → x i = x j → Short x := by
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals
    intro hne he
    first
    | exact (hne rfl).elim
    | exact Or.inl he
    | exact Or.inl he.symm
    | exact Or.inr (Or.inl he)
    | exact Or.inr (Or.inl he.symm)
    | exact Or.inr (Or.inr he)
    | exact Or.inr (Or.inr he.symm)

private theorem entries {α : Type} (l : List α) (hn : l.Nodup) (hl : l.length = 3) :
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
  obtain ⟨a,b,c,h⟩ := shape
  subst l
  obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
  have ma : a ∈ [a,b,c] := List.mem_cons.mpr (Or.inl rfl)
  have mb : b ∈ [a,b,c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mc : c ∈ [a,b,c] := List.mem_cons.mpr
    (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  refine ⟨a,b,c,ma,mb,mc, ?_, ?_, ?_⟩
  · intro he
    exact ha (List.mem_cons.mpr (Or.inl he))
  · intro he
    exact ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl he))))
  · intro he
    exact (List.nodup_cons.mp ht).1 (List.mem_cons.mpr (Or.inl he))

private theorem avoidOne {n : Nat} (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = 3)
    (c : Fin n) : ∃ u v, u ∈ l ∧ v ∈ l ∧ u ≠ c ∧ v ≠ c ∧ u ≠ v := by
  obtain ⟨a,b,d,ma,mb,md,hab,had,hbd⟩ := entries l hn hl
  by_cases ha : a = c
  · exact ⟨b,d,mb,md, fun h => hab (ha.trans h.symm), fun h => had (ha.trans h.symm), hbd⟩
  · by_cases hb : b = c
    · exact ⟨a,d,ma,md,ha, fun h => hbd (hb.trans h.symm),had⟩
    · exact ⟨a,b,ma,mb,ha,hb,hab⟩

private theorem avoidTwo {n : Nat} (l : List (Fin n)) (hn : l.Nodup) (hl : l.length = 3)
    (c d : Fin n) : ∃ u, u ∈ l ∧ u ≠ c ∧ u ≠ d := by
  obtain ⟨u,v,mu,mv,huc,hvc,huv⟩ := avoidOne l hn hl c
  by_cases hu : u = d
  · exact ⟨v,mv,hvc,fun hv => huv (hu.trans hv.symm)⟩
  · exact ⟨u,mu,huc,hu⟩

private def row3 {n : Nat} (a b c : Fin n) (i : Fin 3) : Fin n :=
  if i = 0 then a else if i = 1 then b else c

private theorem row3Inj {n : Nat} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∀ i j, row3 a b c i = row3 a b c j → i = j := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine all3 ?_ ?_ ?_
  all_goals refine all3 ?_ ?_ ?_
  all_goals simp [row3, h10, h20, h21, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

private def tab5 {α : Type} (a b c d e : α) (m : Fin 5) : α :=
  if m = 0 then a else if m = 1 then b else if m = 2 then c else if m = 3 then d else e

private def starA (m : Fin 5) : Fin 3 := tab5 0 1 2 0 0 m
private def starB (m : Fin 5) : Fin 3 := tab5 0 0 0 1 2 m

private theorem starKeys : ∀ u v : Fin 5,
    starA u = starA v → starB u = starB v → u = v := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private def setAt {n : Nat} (x : Choice n) (i : Fin 3) (a : Fin n) : Choice n :=
  fun t => if t = i then a else x t

private theorem setAtListed {n : Nat} {L : ListAssignment (Fin n)} {x : Choice n}
    (hx : ListedLeft L x) {i : Fin 3} {a : Fin n} (ha : a ∈ L (.left i)) :
    ListedLeft L (setAt x i a) := by
  intro t
  by_cases ht : t = i
  · subst t
    simpa [setAt] using ha
  · simpa [setAt, ht] using hx t

-- Five choices consisting of a base and two alterations in each of two rows.
private theorem disjointStar {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D}
    (disjoint : ∀ i j : Fin 3, i ≠ j → ∀ c, c ∈ L (.left i) → c ∈ L (.left j) → False)
    (base : Choice n) (listed : ListedLeft L base) (q0 : Qualifies base D r)
    (j k : Fin 3) (hjk : j ≠ k)
    (qj : ∀ a, a ∈ L (.left j) → Qualifies (setAt base j a) D r)
    (qk : ∀ a, a ∈ L (.left k) → Qualifies (setAt base k a) D r) :
    Certificate L D r := by
  obtain ⟨a,b,ma,mb,ha,hb,hab⟩ := avoidOne _ (hL (.left j)).1 (hL (.left j)).2 (base j)
  obtain ⟨c,d,mc,md,hc,hd,hcd⟩ := avoidOne _ (hL (.left k)).1 (hL (.left k)).2 (base k)
  let xs : Fin 5 → Choice n :=
    tab5 base (setAt base j a) (setAt base j b) (setAt base k c) (setAt base k d)
  have listedAll : ∀ m, ListedLeft L (xs m) :=
    all5 listed (setAtListed listed ma) (setAtListed listed mb)
      (setAtListed listed mc) (setAtListed listed md)
  have qAll : ∀ m, Qualifies (xs m) D r :=
    all5 q0 (qj a ma) (qj b mb) (qk c mc) (qk d md)
  have ej : ∀ m, xs m j = row3 (base j) a b (starA m) := by
    refine all5 ?_ ?_ ?_ ?_ ?_
    · rfl
    · change setAt base j a j = a
      simp [setAt]
    · change setAt base j b j = b
      simp [setAt]
    · change setAt base k c j = base j
      simp [setAt, hjk]
    · change setAt base k d j = base j
      simp [setAt, hjk]
  have ek : ∀ m, xs m k = row3 (base k) c d (starB m) := by
    refine all5 ?_ ?_ ?_ ?_ ?_
    · rfl
    · change setAt base j a k = base k
      simp [setAt, Ne.symm hjk]
    · change setAt base j b k = base k
      simp [setAt, Ne.symm hjk]
    · change setAt base k c k = c
      simp [setAt]
    · change setAt base k d k = d
      simp [setAt]
  refine Or.inr ⟨xs, ?_, listedAll, qAll⟩
  intro u v hp
  have coords (i : Fin 3) : xs u i = xs v i := by
    obtain ⟨t, ht⟩ := (hp (xs u i)).mp ⟨i,rfl⟩
    by_cases he : i = t
    · subst t
      exact ht.symm
    · have mem : xs u i ∈ L (.left t) := by
        rw [← ht]
        exact listedAll v t
      exact (disjoint i t he (xs u i) (listedAll u i) mem).elim
  apply starKeys u v
  · apply row3Inj (Ne.symm ha) (Ne.symm hb) hab
    exact (ej u).symm.trans ((coords j).trans (ej v))
  · apply row3Inj (Ne.symm hc) (Ne.symm hd) hcd
    exact (ek u).symm.trans ((coords k).trans (ek v))

private theorem qualifiesPair {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 3) (a b : Vertex) (ne : a ≠ b)
    (ha : a ∈ D) (hb : b ∈ D)
    (pa : PotentialMatch x a (r ⟨a,ha⟩)) (pb : PotentialMatch x b (r ⟨b,hb⟩)) :
    Qualifies x D r := by
  have one : ([b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.Pairwise.nil⟩
    intro h
    cases h
  have both : ([a,b] : List Vertex).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, one⟩
    intro h
    rcases List.mem_cons.mp h with he | ht
    · exact ne he
    · cases ht
  refine ⟨[a,b], both, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · subst v
      exact ⟨ha,pa⟩
    · rcases List.mem_cons.mp ht with he | ht
      · subst v
        exact ⟨hb,pb⟩
      · cases ht
  · rw [hD]
    exact (by decide : (3 : Nat) ≤ 2 * 2)

private theorem rightNe {i j : Fin 4} (h : i ≠ j) : Vertex.right i ≠ Vertex.right j := by
  intro he
  injection he with he'
  exact h he'

private def Wanted {n : Nat} (a b c t : Fin n) : Prop := t = a ∨ t = b ∨ t = c

private theorem wantedUses {n : Nat} (a b c t : Fin n) :
    Wanted a b c t ↔ Uses (row3 a b c) t := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · intro h
    obtain ⟨i,hi⟩ := h
    have atIndex : ∀ i : Fin 3, row3 a b c i = t → Wanted a b c t :=
      all3 (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
        (fun h => Or.inr (Or.inr h.symm))
    exact atIndex i hi

private theorem repeatAvoid {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {i j : Fin 3} (hne : i ≠ j) {w : Fin n}
    (mi : w ∈ L (.left i)) (mj : w ∈ L (.left j))
    (a b : Fin n) (wa : w ≠ a) (wb : w ≠ b) :
    ∃ x, ListedLeft L x ∧ Short x ∧ ¬ Uses x a ∧ ¬ Uses x b := by
  have spare (t : Fin 3) : ∃ z, z ∈ L (.left t) ∧ z ≠ a ∧ z ≠ b :=
    avoidTwo _ (hL (.left t)).1 (hL (.left t)).2 a b
  let base : Choice n := fun t => Classical.choose (spare t)
  have params (t : Fin 3) : base t ∈ L (.left t) ∧ base t ≠ a ∧ base t ≠ b :=
    Classical.choose_spec (spare t)
  let x := setAt (setAt base i w) j w
  have hi : x i = w := by simp [x, setAt, hne]
  have hj : x j = w := by simp [x, setAt]
  refine ⟨x, setAtListed (setAtListed (fun t => (params t).1) mi) mj,
    collision x i j hne (hi.trans hj.symm), ?_, ?_⟩
  · intro hu
    obtain ⟨t,ht⟩ := hu
    by_cases ei : t = i
    · subst t
      exact wa (hi.symm.trans ht)
    · by_cases ej : t = j
      · subst t
        exact wa (hj.symm.trans ht)
      · exact (params t).2.1 (by simpa [x,setAt,ei,ej] using ht)
  · intro hu
    obtain ⟨t,ht⟩ := hu
    by_cases ei : t = i
    · subst t
      exact wb (hi.symm.trans ht)
    · by_cases ej : t = j
      · subst t
        exact wb (hj.symm.trans ht)
      · exact (params t).2.2 (by simpa [x,setAt,ei,ej] using ht)

/-- (0,3), pattern 111. The three distinct requested right vertices and their
    distinct colors are given on the original domain, not a reordered request. -/
theorem threeRightDistinct {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {D : List Vertex} {r : Request (Fin n) D} (hD : D.length = 3)
    (p q s : Fin 4) (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s)
    (hp : Vertex.right p ∈ D) (hq : Vertex.right q ∈ D) (hs : Vertex.right s ∈ D)
    (ab : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right q,hq⟩)
    (ac : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right s,hs⟩)
    (bc : r ⟨Vertex.right q,hq⟩ ≠ r ⟨Vertex.right s,hs⟩) :
    Certificate L D r := by
  classical
  let a := r ⟨Vertex.right p,hp⟩
  let b := r ⟨Vertex.right q,hq⟩
  let c := r ⟨Vertex.right s,hs⟩
  have qab (x : Choice n) (ha : ¬ Uses x a) (hb : ¬ Uses x b) : Qualifies x D r :=
    qualifiesPair hD (.right p) (.right q) (rightNe pq) hp hq ha hb
  have qac (x : Choice n) (ha : ¬ Uses x a) (hc : ¬ Uses x c) : Qualifies x D r :=
    qualifiesPair hD (.right p) (.right s) (rightNe ps) hp hs ha hc
  have qbc (x : Choice n) (hb : ¬ Uses x b) (hc : ¬ Uses x c) : Qualifies x D r :=
    qualifiesPair hD (.right q) (.right s) (rightNe qs) hq hs hb hc
  have score (x : Choice n) (w : Fin n)
      (one : ∀ t, Uses x t → Wanted a b c t → t = w) : Qualifies x D r := by
    by_cases wa : w = a
    · exact qbc x (fun h => ab (((one b h (Or.inr (Or.inl rfl))).trans wa).symm))
        (fun h => ac (((one c h (Or.inr (Or.inr rfl))).trans wa).symm))
    · by_cases wb : w = b
      · exact qac x (fun h => wa (one a h (Or.inl rfl)).symm)
          (fun h => bc (((one c h (Or.inr (Or.inr rfl))).trans wb).symm))
      · exact qab x (fun h => wa (one a h (Or.inl rfl)).symm)
          (fun h => wb (one b h (Or.inr (Or.inl rfl))).symm)
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · have disjoint (i j : Fin 3) (ne : i ≠ j) (w : Fin n)
        (mi : w ∈ L (.left i)) (mj : w ∈ L (.left j)) : False := by
      by_cases wa : w = a
      · obtain ⟨x,l,sh,nb,nc⟩ := repeatAvoid hL ne mi mj b c
          (fun h => ab (wa.symm.trans h)) (fun h => ac (wa.symm.trans h))
        exact short ⟨x,l,sh,qbc x nb nc⟩
      · by_cases wb : w = b
        · obtain ⟨x,l,sh,na,nc⟩ := repeatAvoid hL ne mi mj a c wa
            (fun h => bc (wb.symm.trans h))
          exact short ⟨x,l,sh,qac x na nc⟩
        · obtain ⟨x,l,sh,na,nb⟩ := repeatAvoid hL ne mi mj a b wa wb
          exact short ⟨x,l,sh,qab x na nb⟩
    by_cases contained : ∃ i : Fin 3, ∀ t, t ∈ L (.left i) → Wanted a b c t
    · obtain ⟨i,hin⟩ := contained
      let rowLists : ListAssignment (Fin n) := fun _ => L (.left i)
      have heq : ∀ t, t ∈ L (.left i) ↔ Uses (row3 a b c) t :=
        blockerPalette (L := rowLists) (fun _ => hL (.left i)) 0 (row3 a b c)
          (fun t ht => (wantedUses a b c t).mp (hin t ht))
      have allGood (x : Choice n) (lx : ListedLeft L x) : Qualifies x D r := by
        apply score x (x i)
        intro t hu hw
        obtain ⟨j,hj⟩ := hu
        by_cases hji : j = i
        · subst j
          exact hj.symm
        · have mt : t ∈ L (.left j) := by rw [← hj]; exact lx j
          exact (disjoint j i hji t mt ((heq t).mpr ((wantedUses a b c t).mp hw))).elim
      have spare (j : Fin 3) : ∃ z, z ∈ L (.left j) ∧ z ≠ a ∧ z ≠ b :=
        avoidTwo _ (hL (.left j)).1 (hL (.left j)).2 a b
      let base : Choice n := fun j => Classical.choose (spare j)
      have lb : ListedLeft L base := fun j => (Classical.choose_spec (spare j)).1
      exact disjointStar hL disjoint base lb (allGood base lb) 0 1 (by decide)
        (fun _ hm => allGood _ (setAtListed lb hm)) (fun _ hm => allGood _ (setAtListed lb hm))
    · have outside (i : Fin 3) : ∃ t, t ∈ L (.left i) ∧ ¬ Wanted a b c t := by
        by_cases found : ∃ t, t ∈ L (.left i) ∧ ¬ Wanted a b c t
        · exact found
        · exfalso
          apply contained
          refine ⟨i, ?_⟩
          intro t ht
          by_cases hw : Wanted a b c t
          · exact hw
          · exact (found ⟨t,ht,hw⟩).elim
      let base : Choice n := fun i => Classical.choose (outside i)
      have lb : ListedLeft L base := fun i => (Classical.choose_spec (outside i)).1
      have no (i : Fin 3) : ¬ Wanted a b c (base i) := (Classical.choose_spec (outside i)).2
      have qbase : Qualifies base D r := by
        apply score base a
        intro t hu ht
        obtain ⟨i,hi⟩ := hu
        have hw : Wanted a b c (base i) := by rw [hi]; exact ht
        exact (no i hw).elim
      have qchange (j : Fin 3) (w : Fin n) : Qualifies (setAt base j w) D r := by
        apply score (setAt base j w) w
        intro t hu ht
        obtain ⟨i,hi⟩ := hu
        by_cases hij : i = j
        · subst i
          simpa [setAt] using hi.symm
        · have same : base i = t := by simpa [setAt,hij] using hi
          have hw : Wanted a b c (base i) := by rw [same]; exact ht
          exact (no i hw).elim
      exact disjointStar hL disjoint base lb qbase 0 1 (by decide)
        (fun w _ => qchange 0 w) (fun w _ => qchange 1 w)

private def SamePalette {n : Nat} (x y : Choice n) : Prop :=
  ∀ c, Uses x c ↔ Uses y c

private theorem changeInBox {n : Nat} {P : Fin 3 → Fin n → Prop} {x : Choice n}
    (hx : ∀ i, P i (x i)) {i : Fin 3} {c : Fin n} (hc : P i c) :
    ∀ j, P j (setAt x i c j) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [setAt] using hc
  · simpa [setAt,h] using hx j

private theorem boxCoords {n : Nat} (P : Fin 3 → Fin n → Prop)
    (noShort : ∀ x : Choice n, (∀ i, P i (x i)) → ¬ Short x)
    {x y : Choice n} (hx : ∀ i, P i (x i)) (hy : ∀ i, P i (y i))
    (same : SamePalette x y) (i : Fin 3) : x i = y i := by
  obtain ⟨j,hj⟩ := (same (x i)).mp ⟨i,rfl⟩
  by_cases h : i = j
  · subst j
    exact hj.symm
  · let z := setAt x j (y j)
    have hz : ∀ k, P k (z k) := changeInBox hx (hy j)
    have he : z i = z j := by simpa [z,setAt,h] using hj.symm
    exact (noShort z hz (collision z i j h he)).elim

private def bitA (m : Fin 5) : Bool := tab5 false true false true false m
private def bitB (m : Fin 5) : Bool := tab5 false false true true false m

private theorem rectangleKeys : ∀ m k : Fin 5, m ≠ 4 → k ≠ 4 →
    bitA m = bitA k → bitB m = bitB k → m = k := by
  refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals refine all5 ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem fourPlus {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D}
    (core : Bool → Bool → Choice n) (extra : Choice n)
    (good : ∀ u v, ListedLeft L (core u v) ∧ Qualifies (core u v) D r)
    (extraGood : ListedLeft L extra ∧ Qualifies extra D r)
    (coreInj : ∀ u v u' v', SamePalette (core u v) (core u' v') → u = u' ∧ v = v')
    (fresh : ∀ u v, ¬ SamePalette extra (core u v)) :
    Certificate L D r := by
  let xs : Fin 5 → Choice n := fun m => if m = 4 then extra else core (bitA m) (bitB m)
  have he (m : Fin 5) (h : m = 4) : xs m = extra := by simp [xs,h]
  have hc (m : Fin 5) (h : m ≠ 4) : xs m = core (bitA m) (bitB m) := by simp [xs,h]
  have allGood (m : Fin 5) : ListedLeft L (xs m) ∧ Qualifies (xs m) D r := by
    by_cases h : m = 4
    · rw [he m h]
      exact extraGood
    · rw [hc m h]
      exact good _ _
  refine Or.inr ⟨xs, ?_, fun m => (allGood m).1, fun m => (allGood m).2⟩
  intro m k same
  change SamePalette (xs m) (xs k) at same
  by_cases hm : m = 4
  · by_cases hk : k = 4
    · exact hm.trans hk.symm
    · rw [he m hm, hc k hk] at same
      exact (fresh _ _ same).elim
  · by_cases hk : k = 4
    · rw [hc m hm, he k hk] at same
      exact (fresh _ _ (fun c => (same c).symm)).elim
    · rw [hc m hm, hc k hk] at same
      obtain ⟨a,b⟩ := coreInj _ _ _ _ same
      exact rectangleKeys m k hm hk a b

private def pair {n : Nat} (a b : Fin n) : Bool → Fin n
  | false => a
  | true => b

private theorem pairInj {n : Nat} {a b : Fin n} (h : a ≠ b) :
    ∀ u v, pair a b u = pair a b v → u = v := by
  intro u v
  cases u <;> cases v <;> simp [pair,h,Ne.symm h]

private theorem freeRows : ∀ t : Fin 3, ∃ j k, j ≠ t ∧ k ≠ t ∧ k ≠ j := by
  refine all3 ?_ ?_ ?_
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

-- c differs from a, so the core rectangle can fix a while banning c.
private theorem mixedOrdered {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {D : List Vertex} {r : Request (Fin n) D} (hD : D.length = 3)
    (t : Fin 3) (p q : Fin 4) (pq : p ≠ q)
    (ht : Vertex.left t ∈ D) (hp : Vertex.right p ∈ D) (hq : Vertex.right q ∈ D)
    (hl : r ⟨Vertex.left t,ht⟩ ∈ L (.left t))
    (ca : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.left t,ht⟩)
    (cd : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right q,hq⟩) :
    Certificate L D r := by
  classical
  let a := r ⟨Vertex.left t,ht⟩
  let c := r ⟨Vertex.right p,hp⟩
  let d := r ⟨Vertex.right q,hq⟩
  have neRight (j : Fin 4) : Vertex.left t ≠ Vertex.right j := by
    intro h
    cases h
  have qc (x : Choice n) (hfix : x t = a) (avoid : ¬ Uses x c) : Qualifies x D r :=
    qualifiesPair hD (.left t) (.right p) (neRight p) ht hp hfix avoid
  have qd (x : Choice n) (hfix : x t = a) (avoid : ¬ Uses x d) : Qualifies x D r :=
    qualifiesPair hD (.left t) (.right q) (neRight q) ht hq hfix avoid
  by_cases short : ∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r
  · exact Or.inl short
  · obtain ⟨j,k,hjt,hkt,hkj⟩ := freeRows t
    let P (i : Fin 3) (v : Fin n) : Prop := v ∈ L (.left i) ∧ v ≠ c ∧ (i = t → v = a)
    have listed (x : Choice n) (hx : ∀ i, P i (x i)) : ListedLeft L x := fun i => (hx i).1
    have avoidsMarkedColor (x : Choice n) (hx : ∀ i, P i (x i)) : ¬ Uses x c := by
      intro e
      obtain ⟨i,hi⟩ := e
      exact (hx i).2.1 hi
    have qualifies (x : Choice n) (hx : ∀ i, P i (x i)) : Qualifies x D r :=
      qc x ((hx t).2.2 rfl) (avoidsMarkedColor x hx)
    have noShort (x : Choice n) (hx : ∀ i, P i (x i)) : ¬ Short x :=
      fun hs => short ⟨x,listed x hx,hs,qualifies x hx⟩
    have spare (i : Fin 3) : ∃ v, v ∈ L (.left i) ∧ v ≠ c ∧ v ≠ c :=
      avoidTwo _ (hL (.left i)).1 (hL (.left i)).2 c c
    let base : Choice n := fun i => Classical.choose (spare i)
    have params (i : Fin 3) : base i ∈ L (.left i) ∧ base i ≠ c ∧ base i ≠ c :=
      Classical.choose_spec (spare i)
    let fixed := setAt base t a
    have fBox : ∀ i, P i (fixed i) := by
      intro i
      by_cases hi : i = t
      · subst i
        simpa [fixed,setAt,P] using (show a ∈ L (.left t) ∧ a ≠ c from ⟨hl,Ne.symm ca⟩)
      · dsimp [P]
        rw [show fixed i = base i by simp [fixed,setAt,hi]]
        exact ⟨(params i).1,(params i).2.1,fun h => (hi h).elim⟩
    obtain ⟨j0,j1,mj0,mj1,nj0,nj1,jne⟩ := avoidOne _ (hL (.left j)).1 (hL (.left j)).2 c
    obtain ⟨k0,k1,mk0,mk1,nk0,nk1,kne⟩ := avoidOne _ (hL (.left k)).1 (hL (.left k)).2 c
    have jPair (u : Bool) : P j (pair j0 j1 u) := by
      have absurd : j = t → False := hjt
      cases u
      · exact ⟨mj0,nj0,fun h => (absurd h).elim⟩
      · exact ⟨mj1,nj1,fun h => (absurd h).elim⟩
    have kPair (v : Bool) : P k (pair k0 k1 v) := by
      cases v
      · exact ⟨mk0,nk0,fun h => (hkt h).elim⟩
      · exact ⟨mk1,nk1,fun h => (hkt h).elim⟩
    let core (u v : Bool) := setAt (setAt fixed j (pair j0 j1 u)) k (pair k0 k1 v)
    have inside (u v : Bool) : ∀ i, P i (core u v i) :=
      changeInBox (changeInBox fBox (jPair u)) (kPair v)
    have atJ (u v : Bool) : core u v j = pair j0 j1 u := by
      simp [core,setAt,Ne.symm hkj]
    have atK (u v : Bool) : core u v k = pair k0 k1 v := by
      simp [core,setAt]
    have coreInj (u v u' v' : Bool) (eq : SamePalette (core u v) (core u' v')) :
        u = u' ∧ v = v' := by
      have jEq := boxCoords P noShort (inside u v) (inside u' v') eq j
      have kEq := boxCoords P noShort (inside u v) (inside u' v') eq k
      exact ⟨pairInj jne u u' ((atJ u v).symm.trans (jEq.trans (atJ u' v'))),
        pairInj kne v v' ((atK u v).symm.trans (kEq.trans (atK u' v')))⟩
    have spareInRow (i : Fin 3) (ni : i ≠ t) (b0 b1 : Fin n)
        (omitC : c ∉ L (.left i))
        (slot : ∀ u v, core u v i = (if i = j then pair b0 b1 u else pair b0 b1 v)) :
        ∃ x, ListedLeft L x ∧ Qualifies x D r ∧ ∀ u v, ¬ SamePalette x (core u v) := by
      obtain ⟨z,mz,n0,n1⟩ := avoidTwo _ (hL (.left i)).1 (hL (.left i)).2 b0 b1
      let x := setAt (core false false) i z
      have nz : z ≠ c := by
        intro he
        apply omitC
        rw [← he]
        exact mz
      have ib : ∀ k, P k (x k) :=
        changeInBox (inside false false) ⟨mz,nz,fun h => (ni h).elim⟩
      refine ⟨x,listed x ib,qualifies x ib, ?_⟩
      intro u v eq
      have e := boxCoords P noShort ib (inside u v) eq i
      have zEq : z = (if i = j then pair b0 b1 u else pair b0 b1 v) := by
        have ex : x i = z := by simp [x,setAt]
        exact ex.symm.trans (e.trans (slot u v))
      by_cases hj : i = j
      · cases u
        · exact n0 (by simpa [hj,pair] using zEq)
        · exact n1 (by simpa [hj,pair] using zEq)
      · cases v
        · exact n0 (by simpa [hj,pair] using zEq)
        · exact n1 (by simpa [hj,pair] using zEq)
    have extra : ∃ x, ListedLeft L x ∧ Qualifies x D r ∧ ∀ u v, ¬ SamePalette x (core u v) := by
      by_cases mcj : c ∈ L (.left j)
      · by_cases mck : c ∈ L (.left k)
        · by_cases ad : a = d
          · have safe (i : Fin 3) : ∃ z, z ∈ L (.left i) ∧ z ≠ c ∧ z ≠ d :=
              avoidTwo _ (hL (.left i)).1 (hL (.left i)).2 c d
            let x : Choice n := fun i => Classical.choose (safe i)
            have spec (i : Fin 3) : x i ∈ L (.left i) ∧ x i ≠ c ∧ x i ≠ d :=
              Classical.choose_spec (safe i)
            have nc : ¬ Uses x c := fun ⟨i,he⟩ => (spec i).2.1 he
            have nd : ¬ Uses x d := fun ⟨i,he⟩ => (spec i).2.2 he
            refine ⟨x,fun i => (spec i).1,qualifiesPair hD (.right p) (.right q)
              (rightNe pq) hp hq nc nd, ?_⟩
            intro u v eq
            exact nd ((eq d).mpr ⟨t,((inside u v t).2.2 rfl).trans ad⟩)
          · have safe (i : Fin 3) : ∃ z, z ∈ L (.left i) ∧ z ≠ d ∧ z ≠ d :=
              avoidTwo _ (hL (.left i)).1 (hL (.left i)).2 d d
            let v0 : Choice n := fun i => Classical.choose (safe i)
            have spec (i : Fin 3) : v0 i ∈ L (.left i) ∧ v0 i ≠ d ∧ v0 i ≠ d :=
              Classical.choose_spec (safe i)
            let x := setAt (setAt v0 t a) j c
            have xd : ∀ i, x i ∈ L (.left i) ∧ x i ≠ d :=
              changeInBox (P := fun i z => z ∈ L (.left i) ∧ z ≠ d)
                (changeInBox (P := fun i z => z ∈ L (.left i) ∧ z ≠ d) (fun i => ⟨(spec i).1,(spec i).2.1⟩) ⟨hl,ad⟩) ⟨mcj,cd⟩
            have xfix : x t = a := by simp [x,setAt,Ne.symm hjt]
            have nd : ¬ Uses x d := fun ⟨i,he⟩ => (xd i).2 he
            refine ⟨x,fun i => (xd i).1,qd x xfix nd, ?_⟩
            intro u v eq
            exact avoidsMarkedColor (core u v) (inside u v) ((eq c).mp ⟨j,by simp [x,setAt]⟩)
        · exact spareInRow k hkt k0 k1 mck (fun u v => by simpa [hkj] using atK u v)
      · exact spareInRow j hjt j0 j1 mcj (fun u v => by simpa using atJ u v)
    obtain ⟨x,lx,qx,fresh⟩ := extra
    exact fourPlus core x (fun u v => ⟨listed _ (inside u v),qualifies _ (inside u v)⟩)
      ⟨lx,qx⟩ coreInj fresh

/-- (1,2), pattern 11, on the original request domain. -/
theorem oneLeftTwoRightDistinct {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {D : List Vertex} {r : Request (Fin n) D}
    (hr : ValidRequest L D r) (hD : D.length = 3)
    (t : Fin 3) (p q : Fin 4) (pq : p ≠ q)
    (ht : Vertex.left t ∈ D) (hp : Vertex.right p ∈ D) (hq : Vertex.right q ∈ D)
    (cd : r ⟨Vertex.right p,hp⟩ ≠ r ⟨Vertex.right q,hq⟩) :
    Certificate L D r := by
  by_cases h : r ⟨Vertex.right p,hp⟩ = r ⟨Vertex.left t,ht⟩
  · exact mixedOrdered hL hD t q p (Ne.symm pq) ht hq hp (hr ⟨Vertex.left t,ht⟩)
      (fun eq => cd (h.trans eq.symm)) (Ne.symm cd)
  · exact mixedOrdered hL hD t p q pq ht hp hq (hr ⟨Vertex.left t,ht⟩) h cd

end FlexK34.OddDistinctRight
