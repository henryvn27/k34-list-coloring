import FlexK34Statement

/-!
Private unchecked candidate: the left-palette reduction in the frozen hand proof.
No upper witness or finite naming is defined here.
-/
namespace FlexK34.LeftPalette

open FlexK34
universe u

abbrev Choice (n : Nat) := Fin 3 → Fin n

def Uses {n : Nat} (x : Choice n) (c : Fin n) : Prop := ∃ i, x i = c

def ListedLeft {n : Nat} (L : ListAssignment (Fin n)) (x : Choice n) : Prop :=
  ∀ i, x i ∈ L (.left i)

def HasRoom {n : Nat} (L : ListAssignment (Fin n)) (x : Choice n) : Prop :=
  ∀ j : Fin 4, ∃ c, c ∈ L (.right j) ∧ ¬ Uses x c

def Blocks {n : Nat} (L : ListAssignment (Fin n)) (j : Fin 4) (x : Choice n) : Prop :=
  ∀ c, c ∈ L (.right j) → Uses x c

def Short {n : Nat} (x : Choice n) : Prop :=
  x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2

def PotentialMatch {n : Nat} (x : Choice n) (v : Vertex) (c : Fin n) : Prop :=
  match v with
  | .left i => x i = c
  | .right _ => ¬ Uses x c

-- A score certificate counts vertices, including different vertices requesting
-- the same color. It need not count *all* potential matches to certify half.
def Qualifies {n : Nat} (x : Choice n) (D : List Vertex) (r : Request (Fin n) D) : Prop :=
  ∃ S : List Vertex, S.Nodup ∧
    (∀ v, v ∈ S → ∃ hd : v ∈ D, PotentialMatch x v (r ⟨v, hd⟩)) ∧
      D.length ≤ 2 * S.length

/-- Realize every potential match, and no other match, for an unblocked left choice. -/
theorem realizeChoice {n : Nat} {L : ListAssignment (Fin n)} {x : Choice n}
    (hx : ListedLeft L x) (room : HasRoom L x)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      (∀ i : Fin 3, f (.left i) = x i) ∧
      (∀ v : {v : Vertex // v ∈ D}, f v.val = r v ↔ PotentialMatch x v.val (r v)) := by
  classical
  have pick : ∀ j : Fin 4, ∃ c : Fin n, c ∈ L (.right j) ∧ ¬ Uses x c ∧
      (∀ hd : Vertex.right j ∈ D,
        ¬ Uses x (r ⟨Vertex.right j, hd⟩) → c = r ⟨Vertex.right j, hd⟩) := by
    intro j
    by_cases hd : Vertex.right j ∈ D
    · by_cases blocked : Uses x (r ⟨Vertex.right j, hd⟩)
      · obtain ⟨c, hc, hu⟩ := room j
        refine ⟨c, hc, hu, ?_⟩
        intro hd' hu'
        exact (hu' blocked).elim
      · refine ⟨r ⟨Vertex.right j, hd⟩, hr ⟨Vertex.right j, hd⟩, blocked, ?_⟩
        intro hd' _
        rfl
    · obtain ⟨c, hc, hu⟩ := room j
      refine ⟨c, hc, hu, ?_⟩
      intro hd' _
      exact (hd hd').elim
  let y : Fin 4 → Fin n := fun j => Classical.choose (pick j)
  have hy (j : Fin 4) : y j ∈ L (.right j) ∧ ¬ Uses x (y j) ∧
      (∀ hd : Vertex.right j ∈ D,
        ¬ Uses x (r ⟨Vertex.right j, hd⟩) → y j = r ⟨Vertex.right j, hd⟩) :=
    Classical.choose_spec (pick j)
  let f : Vertex → Fin n := fun v =>
    match v with
    | .left i => x i
    | .right j => y j
  refine ⟨f, ?_, ?_, ?_⟩
  · constructor
    · intro v
      cases v with
      | left i => exact hx i
      | right j => exact (hy j).1
    · intro i j he
      exact (hy j).2.1 ⟨i, he⟩
  · intro i
    rfl
  · intro v
    obtain ⟨v, hd⟩ := v
    cases v with
    | left i => exact Iff.rfl
    | right j =>
      change y j = r ⟨Vertex.right j, hd⟩ ↔ ¬ Uses x (r ⟨Vertex.right j, hd⟩)
      constructor
      · intro he hu
        rw [← he] at hu
        exact (hy j).2.1 hu
      · exact (hy j).2.2 hd

theorem qualifyingExtends {n : Nat} {L : ListAssignment (Fin n)} {x : Choice n}
    (hx : ListedLeft L x) (room : HasRoom L x)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hq : Qualifies x D r) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length := by
  obtain ⟨S, hnodup, hmatches, hcount⟩ := hq
  obtain ⟨f, hf, _hleft, hiff⟩ := realizeChoice hx room hr
  refine ⟨f, hf, S, ⟨hnodup, ?_⟩, hcount⟩
  intro v hv
  obtain ⟨hd, hm⟩ := hmatches v hv
  exact ⟨hd, (hiff ⟨v, hd⟩).mpr hm⟩

private theorem finThreeCases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Or.inl rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact Or.inr (Or.inl rfl)
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) k
      exact Or.inr (Or.inr rfl)

private theorem usesCases {n : Nat} (x : Choice n) (c : Fin n) :
    Uses x c → c = x 0 ∨ c = x 1 ∨ c = x 2 := by
  intro h
  obtain ⟨i, hi⟩ := h
  rcases finThreeCases i with h0 | h1 | h2
  · subst i
    exact Or.inl hi.symm
  · subst i
    exact Or.inr (Or.inl hi.symm)
  · subst i
    exact Or.inr (Or.inr hi.symm)

private theorem shortUsesTwo {n : Nat} {x : Choice n} (h : Short x) :
    ∃ a b, ∀ c, Uses x c → c = a ∨ c = b := by
  rcases h with h01 | h02 | h12
  · refine ⟨x 0, x 2, ?_⟩
    intro c hc
    rcases usesCases x c hc with e0 | e1 | e2
    · exact Or.inl e0
    · exact Or.inl (e1.trans h01.symm)
    · exact Or.inr e2
  · refine ⟨x 0, x 1, ?_⟩
    intro c hc
    rcases usesCases x c hc with e0 | e1 | e2
    · exact Or.inl e0
    · exact Or.inr e1
    · exact Or.inl (e2.trans h02.symm)
  · refine ⟨x 0, x 1, ?_⟩
    intro c hc
    rcases usesCases x c hc with e0 | e1 | e2
    · exact Or.inl e0
    · exact Or.inr e1
    · exact Or.inr (e2.trans h12.symm)

private theorem threeEntries {α : Type u} (l : List α) (hlen : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  cases l with
  | nil => cases hlen
  | cons a l =>
    cases l with
    | nil =>
      have hbad : 0 = Nat.succ (Nat.succ 0) := Nat.succ.inj hlen
      cases hbad
    | cons b l =>
      cases l with
      | nil =>
        have hbad : 0 = Nat.succ 0 := Nat.succ.inj (Nat.succ.inj hlen)
        cases hbad
      | cons c l =>
        cases l with
        | nil => exact ⟨a, b, c, rfl⟩
        | cons d tail =>
          change Nat.succ (Nat.succ (Nat.succ (Nat.succ tail.length))) = 3 at hlen
          have hbad : Nat.succ tail.length = 0 :=
            Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen))
          cases hbad

private theorem noThreeInTwo {α : Type u} (l : List α) (hn : l.Nodup)
    (hl : l.length = 3) (u v : α) (cover : ∀ c, c ∈ l → c = u ∨ c = v) : False := by
  obtain ⟨a, b, c, he⟩ := threeEntries l hl
  subst l
  have ma : a ∈ [a, b, c] := List.mem_cons.mpr (Or.inl rfl)
  have mb' : b ∈ [b, c] := List.mem_cons.mpr (Or.inl rfl)
  have mc' : c ∈ [b, c] := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have mb : b ∈ [a, b, c] := List.mem_cons.mpr (Or.inr mb')
  have mc : c ∈ [a, b, c] := List.mem_cons.mpr (Or.inr mc')
  obtain ⟨haout, htail⟩ := List.nodup_cons.mp hn
  have hab : a ≠ b := fun h => haout (List.mem_cons.mpr (Or.inl h))
  have hac : a ≠ c := fun h =>
    haout (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
  have hbc : b ≠ c := fun h => (List.nodup_cons.mp htail).1 (List.mem_cons.mpr (Or.inl h))
  rcases cover a ma with ha | ha <;>
    rcases cover b mb with hb | hb <;>
    rcases cover c mc with hc | hc <;>
    first
    | exact hab (ha.trans hb.symm)
    | exact hac (ha.trans hc.symm)
    | exact hbc (hb.trans hc.symm)

theorem shortHasRoom {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {x : Choice n} (hs : Short x) : HasRoom L x := by
  classical
  obtain ⟨a, b, ht⟩ := shortUsesTwo hs
  intro j
  by_cases good : ∃ c, c ∈ L (.right j) ∧ ¬ Uses x c
  · exact good
  · exfalso
    apply noThreeInTwo (L (.right j)) (hL (.right j)).1 (hL (.right j)).2 a b
    intro c hc
    by_cases hu : Uses x c
    · exact ht c hu
    · exact (good ⟨c, hc, hu⟩).elim

theorem shortQualifyingSuffices {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) {x : Choice n} (hx : ListedLeft L x) (hs : Short x)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (hq : Qualifies x D r) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length :=
  qualifyingExtends hx (shortHasRoom hL hs) hr hq

-- The right list blocks only its own extensional palette, never another triple.
theorem blockerPalette {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (j : Fin 4) (x : Choice n)
    (hb : Blocks L j x) : ∀ c, c ∈ L (.right j) ↔ Uses x c := by
  classical
  intro c
  refine ⟨hb c, ?_⟩
  intro hu
  by_cases hc : c ∈ L (.right j)
  · exact hc
  · exfalso
    have avoid : ∀ w, w ∈ L (.right j) → w ≠ c := by
      intro w hw he
      rw [he] at hw
      exact hc hw
    have hn := (hL (.right j)).1
    have hl := (hL (.right j)).2
    rcases usesCases x c hu with h0 | h1 | h2
    · apply noThreeInTwo _ hn hl (x 1) (x 2)
      intro w hw
      rcases usesCases x w (hb w hw) with e0 | e1 | e2
      · exact (avoid w hw (e0.trans h0.symm)).elim
      · exact Or.inl e1
      · exact Or.inr e2
    · apply noThreeInTwo _ hn hl (x 0) (x 2)
      intro w hw
      rcases usesCases x w (hb w hw) with e0 | e1 | e2
      · exact Or.inl e0
      · exact (avoid w hw (e1.trans h1.symm)).elim
      · exact Or.inr e2
    · apply noThreeInTwo _ hn hl (x 0) (x 1)
      intro w hw
      rcases usesCases x w (hb w hw) with e0 | e1 | e2
      · exact Or.inl e0
      · exact Or.inr e1
      · exact (avoid w hw (e2.trans h2.symm)).elim

/-- Five pairwise different blocked palettes would give an injection into four
    right indices. This lemma stops before the finite pigeonhole step. -/
theorem distinctBlockedGiveInjection {n : Nat} {L : ListAssignment (Fin n)}
    (hL : ThreeElementLists L) (x : Fin 5 → Choice n)
    (different : ∀ a b, (∀ c, Uses (x a) c ↔ Uses (x b) c) → a = b)
    (blocked : ∀ a, ∃ j : Fin 4, Blocks L j (x a)) :
    ∃ pick : Fin 5 → Fin 4, ∀ a b, pick a = pick b → a = b := by
  let pick : Fin 5 → Fin 4 := fun a => Classical.choose (blocked a)
  have hp (a : Fin 5) : Blocks L (pick a) (x a) := Classical.choose_spec (blocked a)
  refine ⟨pick, ?_⟩
  intro a b hab
  apply different a b
  intro c
  have hA := blockerPalette hL (pick a) (x a) (hp a) c
  have hB := blockerPalette hL (pick b) (x b) (hp b) c
  rw [hab] at hA
  exact hA.symm.trans hB

private theorem roomOrBlocker {n : Nat} (L : ListAssignment (Fin n)) (x : Choice n) :
    HasRoom L x ∨ ∃ j : Fin 4, Blocks L j x := by
  classical
  by_cases found : ∃ j : Fin 4, Blocks L j x
  · exact Or.inr found
  · apply Or.inl
    intro j
    by_cases room : ∃ c, c ∈ L (.right j) ∧ ¬ Uses x c
    · exact room
    · exfalso
      apply found
      refine ⟨j, ?_⟩
      intro c hc
      by_cases hu : Uses x c
      · exact hu
      · exact (room ⟨c, hc, hu⟩).elim

/-- Standard finite pigeonhole fact, still to be proved or imported on this route. -/
def NoFiveIntoFour : Prop :=
  ¬ (∃ pick : Fin 5 → Fin 4, ∀ a b, pick a = pick b → a = b)

/-- The five-palette arm, conditional only on the explicit pigeonhole fact and
    the actual certificate choices supplied by a case. -/
theorem fiveQualifyingSuffice {n : Nat} {L : ListAssignment (Fin n)}
    (pigeonhole : NoFiveIntoFour) (hL : ThreeElementLists L)
    {D : List Vertex} {r : Request (Fin n) D} (hr : ValidRequest L D r)
    (x : Fin 5 → Choice n)
    (different : ∀ a b, (∀ c, Uses (x a) c ↔ Uses (x b) c) → a = b)
    (listed : ∀ a, ListedLeft L (x a)) (qualifies : ∀ a, Qualifies (x a) D r) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length := by
  classical
  by_cases ready : ∃ a, HasRoom L (x a)
  · obtain ⟨a, ha⟩ := ready
    exact qualifyingExtends (listed a) ha hr (qualifies a)
  · have allBlocked : ∀ a, ∃ j : Fin 4, Blocks L j (x a) := by
      intro a
      rcases roomOrBlocker L (x a) with ha | hb
      · exact (ready ⟨a, ha⟩).elim
      · exact hb
    exact (pigeonhole (distinctBlockedGiveInjection hL x different allBlocked)).elim

end FlexK34.LeftPalette
