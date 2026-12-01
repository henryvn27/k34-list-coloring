import Init

/-!
Text-only draft. Not elaborated, not a proof, and not a Comparator input.
The frozen paper specialization is tracked outside this file.
-/
namespace FlexK34

universe u

inductive Vertex : Type where
  | left : Fin 3 → Vertex
  | right : Fin 4 → Vertex

def ListAssignment (Color : Type u) := Vertex → List Color

def ThreeElementLists {Color : Type u} (L : ListAssignment Color) : Prop :=
  ∀ v, (L v).Nodup ∧ (L v).length = 3

-- A nodup list enumerates a domain. Order carries no mathematical content.
def Request (Color : Type u) (D : List Vertex) :=
  {v : Vertex // v ∈ D} → Color

def ValidRequest {Color : Type u} (L : ListAssignment Color)
    (D : List Vertex) (r : Request Color D) : Prop :=
  ∀ v : {v : Vertex // v ∈ D}, r v ∈ L v.val

def Proper {Color : Type u} (L : ListAssignment Color)
    (f : Vertex → Color) : Prop :=
  (∀ v, f v ∈ L v) ∧
  (∀ i : Fin 3, ∀ j : Fin 4, f (.left i) ≠ f (.right j))

-- Each entry is a distinct member of D that meets its own request.
-- Witnessing a subset avoids a decidable-equality assumption on Color.
def SatisfiedSubset {Color : Type u} (D : List Vertex)
    (r : Request Color D) (f : Vertex → Color) (S : List Vertex) : Prop :=
  S.Nodup ∧
    ∀ v, v ∈ S → ∃ hv : v ∈ D, f v = r ⟨v, hv⟩

def AtLeastHalf : Prop :=
  ∀ (Color : Type u) (L : ListAssignment Color), ThreeElementLists L →
    ∀ (D : List Vertex), D.Nodup → D ≠ [] →
      ∀ r : Request Color D, ValidRequest L D r →
        ∃ f : Vertex → Color, Proper L f ∧
          ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length

def upperLists : ListAssignment (Fin 3) := fun _ => [0, 1, 2]

def edgeDomain : List Vertex := [.left 0, .right 0]

def edgeRequest : Request (Fin 3) edgeDomain := fun _ => 0

def ExactUpperWitness : Prop :=
  ThreeElementLists upperLists ∧ edgeDomain.Nodup ∧ edgeDomain.length = 2 ∧
  ValidRequest upperLists edgeDomain edgeRequest ∧
  (∃ f : Vertex → Fin 3, Proper upperLists f ∧
    ∃ S : List Vertex, SatisfiedSubset edgeDomain edgeRequest f S ∧ S.length = 1) ∧
  (∀ f : Vertex → Fin 3, Proper upperLists f →
    ∀ S : List Vertex, SatisfiedSubset edgeDomain edgeRequest f S → S.length ≤ 1)

def ExactHalf : Prop :=
  AtLeastHalf.{u} ∧ ExactUpperWitness

end FlexK34
