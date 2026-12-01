import FlexK34Statement

/-!
Private unchecked candidate. Not elaborated or executed.
The import must resolve to the frozen statement on the trusted side.
The upper theorem is unconditional; the lower and exact assembly are
conditional on an actual finite proof and faithful views.
-/
namespace FlexK34.Candidate

open FlexK34

universe u

private theorem memPair {α : Type u} {v a b : α}
    (h : v ∈ [a, b]) : v = a ∨ v = b := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr h
    · cases h

private theorem nodupOne {α : Type u} (a : α) : ([a] : List α).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, List.Pairwise.nil⟩
  intro h
  cases h

private theorem nodupTwo {α : Type u} {a b : α} (hne : a ≠ b) :
    ([a, b] : List α).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, nodupOne b⟩
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact hne h
  · cases h

private theorem zeroNeOne : (0 : Fin 3) ≠ 1 := by decide
private theorem zeroNeTwo : (0 : Fin 3) ≠ 2 := by decide
private theorem oneNeTwo : (1 : Fin 3) ≠ 2 := by decide

private theorem zeroListed : (0 : Fin 3) ∈ [0, 1, 2] :=
  List.mem_cons.mpr (Or.inl rfl)

private theorem oneListed : (1 : Fin 3) ∈ [0, 1, 2] :=
  List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

private theorem upperListsThree : ThreeElementLists upperLists := by
  intro v
  change ([0, 1, 2] : List (Fin 3)).Nodup ∧ ([0, 1, 2] : List (Fin 3)).length = 3
  refine ⟨List.nodup_cons.mpr ⟨?_, nodupTwo oneNeTwo⟩, rfl⟩
  intro h
  rcases memPair h with h | h
  · exact zeroNeOne h
  · exact zeroNeTwo h

private theorem edgeDistinct : Vertex.left 0 ≠ Vertex.right 0 := by
  intro h
  cases h

private def attainingColor : Vertex → Fin 3
  | .left _ => 0
  | .right _ => 1

private theorem attainingProper : Proper upperLists attainingColor := by
  refine ⟨?_, ?_⟩
  · intro v
    cases v with
    | left i => exact zeroListed
    | right j => exact oneListed
  · intro i j
    exact zeroNeOne

private theorem attainingOne :
    SatisfiedSubset edgeDomain edgeRequest attainingColor [Vertex.left 0] := by
  refine ⟨nodupOne _, ?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with heq | hn
  · subst v
    have hd : Vertex.left 0 ∈ edgeDomain := List.mem_cons.mpr (Or.inl rfl)
    exact ⟨hd, rfl⟩
  · cases hn

private theorem edgeCannotBoth (f : Vertex → Fin 3) (hp : Proper upperLists f)
    (hl : f (.left 0) = 0) (hr : f (.right 0) = 0) : False :=
  hp.2 0 0 (hl.trans hr.symm)

private theorem edgeMatchesAtMostOne (f : Vertex → Fin 3)
    (hp : Proper upperLists f) (S : List Vertex)
    (hs : SatisfiedSubset edgeDomain edgeRequest f S) : S.length ≤ 1 := by
  cases S with
  | nil => exact Nat.zero_le 1
  | cons a rest =>
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons b tail =>
      have ha : a ∈ a :: b :: tail := List.mem_cons.mpr (Or.inl rfl)
      have hbTail : b ∈ b :: tail := List.mem_cons.mpr (Or.inl rfl)
      have hb : b ∈ a :: b :: tail := List.mem_cons.mpr (Or.inr hbTail)
      have hab : a ≠ b := by
        intro h
        exact (List.nodup_cons.mp hs.1).1 (List.mem_cons.mpr (Or.inl h))
      obtain ⟨hda, hfa⟩ := hs.2 a ha
      obtain ⟨hdb, hfb⟩ := hs.2 b hb
      change f a = (0 : Fin 3) at hfa
      change f b = (0 : Fin 3) at hfb
      have sidesA : a = Vertex.left 0 ∨ a = Vertex.right 0 := memPair hda
      have sidesB : b = Vertex.left 0 ∨ b = Vertex.right 0 := memPair hdb
      apply False.elim
      rcases sidesA with hal | har
      · rcases sidesB with hbl | hbr
        · exact hab (hal.trans hbl.symm)
        · exact edgeCannotBoth f hp
            ((congrArg f hal.symm).trans hfa) ((congrArg f hbr.symm).trans hfb)
      · rcases sidesB with hbl | hbr
        · exact edgeCannotBoth f hp
            ((congrArg f hbl.symm).trans hfb) ((congrArg f har.symm).trans hfa)
        · exact hab (har.trans hbr.symm)

/-- Candidate proof of the exact frozen upper component. -/
theorem upperWitness : ExactUpperWitness := by
  refine ⟨upperListsThree, nodupTwo edgeDistinct, rfl, ?_, ?_, edgeMatchesAtMostOne⟩
  · intro v
    exact zeroListed
  · exact ⟨attainingColor, attainingProper, [Vertex.left 0], attainingOne, rfl⟩

/-- A proof obligation on finite codes, not a supplied theorem. -/
def FiniteLower : Prop :=
  ∀ (n : Nat) (L : ListAssignment (Fin n)), ThreeElementLists L →
    ∀ (D : List Vertex), D.Nodup → D ≠ [] →
      ∀ r : Request (Fin n) D, ValidRequest L D r →
        ∃ f : Vertex → Fin n, Proper L f ∧
          ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length

/-- A faithful view of this instance only: no finite assumption on Color. -/
structure PaletteView {Color : Type u} (L : ListAssignment Color)
    (D : List Vertex) (r : Request Color D) where
  size : Nat
  codes : ListAssignment (Fin size)
  codeRequest : Request (Fin size) D
  decode : Fin size → Color
  faithful : ∀ i j, decode i = decode j → i = j
  lists : ∀ v, (codes v).map decode = L v
  requests : ∀ v, decode (codeRequest v) = r v
  threeCodes : ThreeElementLists codes
  validCodes : ValidRequest codes D codeRequest

/-- The outstanding view-construction obligation, without color equality input. -/
def HasPaletteViews : Prop :=
  ∀ (Color : Type u) (L : ListAssignment Color), ThreeElementLists L →
    ∀ (D : List Vertex), D.Nodup → D ≠ [] →
      ∀ (r : Request Color D), ValidRequest L D r → Nonempty (PaletteView L D r)

/-- A faithful decoding transfers the same matched subset, with no new count. -/
theorem liftFiniteSolution {Color : Type u} {L : ListAssignment Color}
    {D : List Vertex} {r : Request Color D} (view : PaletteView L D r)
    (sol : ∃ g : Vertex → Fin view.size, Proper view.codes g ∧
      ∃ S : List Vertex, SatisfiedSubset D view.codeRequest g S ∧ D.length ≤ 2 * S.length) :
    ∃ f : Vertex → Color, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length := by
  obtain ⟨g, hg, S, hS, hcount⟩ := sol
  refine ⟨fun v => view.decode (g v), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro v
      rw [← view.lists v]
      exact List.mem_map.mpr ⟨g v, hg.1 v, rfl⟩
    · intro i j heq
      exact hg.2 i j (view.faithful _ _ heq)
  · refine ⟨S, ?_, hcount⟩
    refine ⟨hS.1, ?_⟩
    intro v hv
    obtain ⟨hd, hm⟩ := hS.2 v hv
    exact ⟨hd, (congrArg view.decode hm).trans (view.requests ⟨v, hd⟩)⟩

theorem lowerOfFiniteAndViews (finiteLower : FiniteLower)
    (views : HasPaletteViews.{u}) : AtLeastHalf.{u} := by
  intro Color L hL D hD hnonempty r hr
  obtain ⟨view⟩ := views Color L hL D hD hnonempty r hr
  exact liftFiniteSolution view
    (finiteLower view.size view.codes view.threeCodes D hD hnonempty
      view.codeRequest view.validCodes)

/-- Conditional assembly; this does not prove the exact claim unconditionally. -/
theorem exactOfFiniteAndViews (finiteLower : FiniteLower)
    (views : HasPaletteViews.{u}) : ExactHalf.{u} :=
  ⟨lowerOfFiniteAndViews finiteLower views, upperWitness⟩

/-- Equality reflection on named occurrences, without assuming DecidableEq Color. -/
theorem namedColorsEqOrNe {Color : Type u} {n : Nat} (decode : Fin n → Color)
    (faithful : ∀ i j, decode i = decode j → i = j) (i j : Fin n) :
    decode i = decode j ∨ decode i ≠ decode j := by
  cases (inferInstance : Decidable (i = j)) with
  | isTrue h => exact Or.inl (congrArg decode h)
  | isFalse h => exact Or.inr (fun heq => h (faithful i j heq))

end FlexK34.Candidate
