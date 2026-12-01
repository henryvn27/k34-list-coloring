import FlexK34LowerDependencies

/-!
Private unchecked candidates for both total-one cases and the total-three
repeated-right cases. No candidate execution or elaboration.
-/
namespace FlexK34.OddSmall

open FlexK34 FlexK34.LeftPalette FlexK34.LowerDependencies

def Certificate {n : Nat} (L : ListAssignment (Fin n))
    (D : List Vertex) (r : Request (Fin n) D) : Prop :=
  (∃ x, ListedLeft L x ∧ Short x ∧ Qualifies x D r) ∨
  (∃ xs : Fin 5 → Choice n,
    (∀ a b, (∀ c, Uses (xs a) c ↔ Uses (xs b) c) → a = b) ∧
    (∀ a, ListedLeft L (xs a)) ∧ (∀ a, Qualifies (xs a) D r))

theorem solveCertificate {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (cert : Certificate L D r) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length := by
  rcases cert with ⟨x, hx, hs, hq⟩ | ⟨xs, hd, hx, hq⟩
  · exact shortQualifyingSuffices hL hx hs hr hq
  · exact fiveQualifyingSuffice noFiveIntoFour hL hr xs hd hx hq

private theorem fin3All {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  exact Fin.cases h2 (fun z => Fin.elim0 z) k

private theorem fin5All {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  refine Fin.cases h2 (fun l => ?_) k
  refine Fin.cases h3 (fun m => ?_) l
  exact Fin.cases h4 (fun z => Fin.elim0 z) m

private theorem shortFromCollision {n : Nat} (x : Choice n) :
    ∀ i j : Fin 3, i ≠ j → x i = x j → Short x := by
  refine fin3All ?_ ?_ ?_
  all_goals refine fin3All ?_ ?_ ?_
  all_goals
    intro hn h
    first
    | exact (hn rfl).elim
    | exact Or.inl h
    | exact Or.inl h.symm
    | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inl h.symm)
    | exact Or.inr (Or.inr h)
    | exact Or.inr (Or.inr h.symm)

-- Counting rule in the frozen hand proof: if every assignment in a box
-- qualifies, a shared color in different coordinate rows yields a short choice.
private theorem boxCertificate {n : Nat} {L : ListAssignment (Fin n)}
    {D : List Vertex} {r : Request (Fin n) D} (P : Fin 3 → Fin n → Prop)
    (good : ∀ x : Choice n, (∀ i, P i (x i)) → ListedLeft L x ∧ Qualifies x D r)
    (xs : Fin 5 → Choice n) (inside : ∀ a i, P i (xs a i))
    (separate : ∀ a b, (∀ i, xs a i = xs b i) → a = b) : Certificate L D r := by
  classical
  by_cases short : ∃ x : Choice n, (∀ i, P i (x i)) ∧ Short x
  · obtain ⟨x, hin, hs⟩ := short
    exact Or.inl ⟨x, (good x hin).1, hs, (good x hin).2⟩
  · apply Or.inr
    refine ⟨xs, ?_, fun a => (good (xs a) (inside a)).1,
      fun a => (good (xs a) (inside a)).2⟩
    intro a b he
    apply separate a b
    intro i
    obtain ⟨j, hj⟩ := (he (xs a i)).mp ⟨i, rfl⟩
    by_cases hij : i = j
    · subst j
      exact hj.symm
    · let mix : Choice n := fun k => if k = j then xs b j else xs a k
      have hm : ∀ k, P k (mix k) := by
        intro k
        by_cases hkj : k = j
        · subst k
          simpa [mix] using inside b j
        · simpa [mix, hkj] using inside a k
      have hsame : mix i = mix j := by
        simpa [mix, hij] using hj.symm
      exact (short ⟨mix, hm, shortFromCollision mix i j hij hsame⟩).elim

private theorem threeEntries {α : Type} (l : List α) (hlen : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  cases l with
  | nil => cases hlen
  | cons a l =>
    cases l with
    | nil =>
      have bad : 0 = Nat.succ (Nat.succ 0) := Nat.succ.inj hlen
      cases bad
    | cons b l =>
      cases l with
      | nil =>
        have bad : 0 = Nat.succ 0 := Nat.succ.inj (Nat.succ.inj hlen)
        cases bad
      | cons c l =>
        cases l with
        | nil => exact ⟨a, b, c, rfl⟩
        | cons d tail =>
          have bad : Nat.succ tail.length = 0 :=
            Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen))
          cases bad

private theorem distinctEntries {α : Type} {a b c : α}
    (hn : ([a, b, c] : List α).Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨hout, htail⟩ := List.nodup_cons.mp hn
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact hout (List.mem_cons.mpr (Or.inl he))
  · intro he
    exact hout (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl he))))
  · intro he
    exact (List.nodup_cons.mp htail).1 (List.mem_cons.mpr (Or.inl he))

private structure ThreeRow {n : Nat} (l : List (Fin n)) where
  value : Fin 3 → Fin n
  listed : ∀ i, value i ∈ l
  distinct : ∀ i j, value i = value j → i = j

private def triple {n : Nat} (a b c : Fin n) (i : Fin 3) : Fin n :=
  if i = 0 then a else if i = 1 then b else c

private theorem makeThreeRow {n : Nat} (l : List (Fin n)) (hn : l.Nodup)
    (hl : l.length = 3) : Nonempty (ThreeRow l) := by
  obtain ⟨a, b, c, he⟩ := threeEntries l hl
  subst l
  obtain ⟨hab, hac, hbc⟩ := distinctEntries hn
  have ma : a ∈ [a, b, c] := List.mem_cons.mpr (Or.inl rfl)
  have mb : b ∈ [a, b, c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mc : c ∈ [a, b, c] := List.mem_cons.mpr
    (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  have d10 : (1 : Fin 3) ≠ 0 := by decide
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨⟨triple a b c, ?_, ?_⟩⟩
  · refine fin3All ?_ ?_ ?_
    · simpa [triple] using ma
    · simpa [triple, d10] using mb
    · simpa [triple, d20, d21] using mc
  · refine fin3All ?_ ?_ ?_
    all_goals refine fin3All ?_ ?_ ?_
    all_goals simp [triple, d10, d20, d21, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

private theorem twoOther : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j := by
  refine fin3All ?_ ?_ ?_
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

-- Five explicit members of a 3 by 3 rectangle: (0,0),(1,0),(2,0),(0,1),(1,1).
private def rowKey (a : Fin 5) : Fin 3 :=
  if a = 0 ∨ a = 3 then 0 else if a = 1 ∨ a = 4 then 1 else 2

private def columnKey (a : Fin 5) : Fin 3 :=
  if a = 3 ∨ a = 4 then 1 else 0

private theorem rectangleKeys : ∀ a b : Fin 5,
    rowKey a = rowKey b → columnKey a = columnKey b → a = b := by
  refine fin5All ?_ ?_ ?_ ?_ ?_
  all_goals refine fin5All ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem fixedLeftBox {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (i : Fin 3) (c : Fin n)
    (hc : c ∈ L (.left i)) (hq : ∀ x : Choice n, x i = c → Qualifies x D r) :
    Certificate L D r := by
  obtain ⟨j, k, hji, hki, hkj⟩ := twoOther i
  let rows (t : Fin 3) : ThreeRow (L (.left t)) :=
    Classical.choice (makeThreeRow _ (hL (.left t)).1 (hL (.left t)).2)
  let xs (m : Fin 5) (t : Fin 3) : Fin n :=
    if t = i then c else if t = j then (rows t).value (rowKey m) else (rows t).value (columnKey m)
  let P (t : Fin 3) (a : Fin n) : Prop := a ∈ L (.left t) ∧ (t = i → a = c)
  refine boxCertificate P ?_ xs ?_ ?_
  · intro x h
    exact ⟨fun t => (h t).1, hq x ((h i).2 rfl)⟩
  · intro m t
    change xs m t ∈ L (.left t) ∧ (t = i → xs m t = c)
    by_cases hti : t = i
    · subst t
      constructor
      · simpa [xs] using hc
      · intro _
        simp [xs]
    · constructor
      · by_cases htj : t = j
        · simp only [xs, if_neg hti, if_pos htj]
          exact (rows t).listed (rowKey m)
        · simp only [xs, if_neg hti, if_neg htj]
          exact (rows t).listed (columnKey m)
      · intro he
        exact (hti he).elim
  · intro a b he
    apply rectangleKeys a b
    · apply (rows j).distinct
      simpa [xs, hji] using he j
    · apply (rows k).distinct
      simpa [xs, hki, hkj] using he k

private structure TwoRow {n : Nat} (l : List (Fin n)) (ban : Fin n) where
  value : Bool → Fin n
  listed : ∀ b, value b ∈ l
  avoids : ∀ b, value b ≠ ban
  distinct : ∀ a b, value a = value b → a = b

private def pair {n : Nat} (a b : Fin n) : Bool → Fin n
  | false => a
  | true => b

private theorem makePairRow {n : Nat} {l : List (Fin n)} {ban a b : Fin n}
    (ha : a ∈ l) (hb : b ∈ l) (ha' : a ≠ ban) (hb' : b ≠ ban) (hab : a ≠ b) :
    Nonempty (TwoRow l ban) := by
  refine ⟨⟨pair a b, ?_, ?_, ?_⟩⟩
  · intro x
    cases x
    · exact ha
    · exact hb
  · intro x
    cases x
    · exact ha'
    · exact hb'
  · intro x y
    cases x <;> cases y <;> simp [pair, hab, Ne.symm hab]

private theorem makeTwoRow {n : Nat} (l : List (Fin n)) (hn : l.Nodup)
    (hl : l.length = 3) (ban : Fin n) : Nonempty (TwoRow l ban) := by
  obtain ⟨a, b, c, he⟩ := threeEntries l hl
  subst l
  obtain ⟨hab, hac, hbc⟩ := distinctEntries hn
  have ma : a ∈ [a, b, c] := List.mem_cons.mpr (Or.inl rfl)
  have mb : b ∈ [a, b, c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mc : c ∈ [a, b, c] := List.mem_cons.mpr
    (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  by_cases ha : a = ban
  · exact makePairRow mb mc (fun h => hab (ha.trans h.symm))
      (fun h => hac (ha.trans h.symm)) hbc
  · by_cases hb : b = ban
    · exact makePairRow ma mc ha (fun h => hbc (hb.trans h.symm)) hac
    · exact makePairRow ma mb ha hb hab

-- Five explicit members of the binary cube: 000, 100, 010, 001, 110.
private def bitKey (a : Fin 5) (i : Fin 3) : Bool :=
  if i = 0 then decide (a = 1 ∨ a = 4)
  else if i = 1 then decide (a = 2 ∨ a = 4)
  else decide (a = 3)

private theorem cubeKeys : ∀ a b : Fin 5,
    bitKey a 0 = bitKey b 0 → bitKey a 1 = bitKey b 1 →
    bitKey a 2 = bitKey b 2 → a = b := by
  refine fin5All ?_ ?_ ?_ ?_ ?_
  all_goals refine fin5All ?_ ?_ ?_ ?_ ?_
  all_goals decide

private theorem banBox {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (ban : Fin n)
    (hq : ∀ x : Choice n, ¬ Uses x ban → Qualifies x D r) :
    Certificate L D r := by
  let rows (i : Fin 3) : TwoRow (L (.left i)) ban :=
    Classical.choice (makeTwoRow _ (hL (.left i)).1 (hL (.left i)).2 ban)
  let xs (a : Fin 5) (i : Fin 3) : Fin n := (rows i).value (bitKey a i)
  let P (i : Fin 3) (c : Fin n) : Prop := c ∈ L (.left i) ∧ c ≠ ban
  refine boxCertificate P ?_ xs ?_ ?_
  · intro x h
    refine ⟨fun i => (h i).1, hq x ?_⟩
    intro hu
    obtain ⟨i, hi⟩ := hu
    exact (h i).2 hi
  · intro a i
    exact ⟨(rows i).listed _, (rows i).avoids _⟩
  · intro a b he
    exact cubeKeys a b ((rows 0).distinct _ _ (he 0))
      ((rows 1).distinct _ _ (he 1)) ((rows 2).distinct _ _ (he 2))

private theorem nodupSingleton (v : Vertex) : ([v] : List Vertex).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, List.Pairwise.nil⟩
  intro h
  cases h

private theorem qualifiesOne {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 1) (v : Vertex) (hv : v ∈ D)
    (hm : PotentialMatch x v (r ⟨v, hv⟩)) : Qualifies x D r := by
  refine ⟨[v], nodupSingleton v, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with he | hn
    · subst w
      exact ⟨hv, hm⟩
    · cases hn
  · rw [hD]
    exact (by decide : (1 : Nat) ≤ 2 * 1)

private theorem qualifiesTwoAtThree {n : Nat} {D : List Vertex} {r : Request (Fin n) D}
    {x : Choice n} (hD : D.length = 3) (a b : Vertex) (hne : a ≠ b)
    (ha : a ∈ D) (hb : b ∈ D)
    (hma : PotentialMatch x a (r ⟨a, ha⟩)) (hmb : PotentialMatch x b (r ⟨b, hb⟩)) :
    Qualifies x D r := by
  have nd : ([a, b] : List Vertex).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, nodupSingleton b⟩
    intro h
    rcases List.mem_cons.mp h with he | hn
    · exact hne he
    · cases hn
  refine ⟨[a, b], nd, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with he | ht
    · subst w
      exact ⟨ha, hma⟩
    · rcases List.mem_cons.mp ht with he | hn
      · subst w
        exact ⟨hb, hmb⟩
      · cases hn
  · rw [hD]
    exact (by decide : (3 : Nat) ≤ 2 * 2)

theorem oneLeft {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hD : D.length = 1) (i : Fin 3) (hi : Vertex.left i ∈ D) :
    Certificate L D r := by
  apply fixedLeftBox hL i (r ⟨Vertex.left i, hi⟩) (hr ⟨Vertex.left i, hi⟩)
  intro x hx
  exact qualifiesOne hD (.left i) hi hx

theorem oneRight {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D}
    (hD : D.length = 1) (j : Fin 4) (hj : Vertex.right j ∈ D) :
    Certificate L D r := by
  apply banBox hL (r ⟨Vertex.right j, hj⟩)
  intro x hx
  exact qualifiesOne hD (.right j) hj hx

/-- Both total-one splits, stated directly on the frozen request domain. -/
theorem oneRequest {n : Nat} {L : ListAssignment (Fin n)} (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hD : D.length = 1) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length := by
  apply solveCertificate hL hr
  cases D with
  | nil => cases hD
  | cons v tail =>
    have hv : v ∈ v :: tail := List.mem_cons.mpr (Or.inl rfl)
    cases v with
    | left i => exact oneLeft hL hr hD i hv
    | right j => exact oneRight hL hD j hv

/-- Covers (0,3) with multiplicity 3 or 21, and (1,2) with multiplicity 2,
    once the two distinct right request vertices are supplied. -/
theorem repeatedRightAtThree {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {D : List Vertex} {r : Request (Fin n) D}
    (hD : D.length = 3) (j k : Fin 4) (hne : j ≠ k)
    (hj : Vertex.right j ∈ D) (hk : Vertex.right k ∈ D)
    (same : r ⟨Vertex.right j, hj⟩ = r ⟨Vertex.right k, hk⟩) :
    Certificate L D r := by
  apply banBox hL (r ⟨Vertex.right j, hj⟩)
  intro x hx
  have hneV : Vertex.right j ≠ Vertex.right k := by
    intro he
    injection he with hij
    exact hne hij
  apply qualifiesTwoAtThree hD (.right j) (.right k) hneV hj hk hx
  change ¬ Uses x (r ⟨Vertex.right k, hk⟩)
  rw [← same]
  exact hx

theorem threeWithRepeatedRight {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {D : List Vertex} {r : Request (Fin n) D}
    (hr : ValidRequest L D r) (hD : D.length = 3) (j k : Fin 4) (hne : j ≠ k)
    (hj : Vertex.right j ∈ D) (hk : Vertex.right k ∈ D)
    (same : r ⟨Vertex.right j, hj⟩ = r ⟨Vertex.right k, hk⟩) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length :=
  solveCertificate hL hr (repeatedRightAtThree hL hD j k hne hj hk same)

end FlexK34.OddSmall
