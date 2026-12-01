import FlexK34Statement

/-! Independently spelled proposition for trusted-side review. Unchecked. -/
namespace K34Expected
open FlexK34
universe u

def listsOK {C : Type u} (L : Vertex → List C) : Prop :=
  ∀ v : Vertex, (L v).Nodup ∧ (L v).length = 3

def legal {C : Type u} (L : Vertex → List C) (f : Vertex → C) : Prop :=
  (∀ v : Vertex, f v ∈ L v) ∧
  (∀ i : Fin 3, ∀ j : Fin 4, f (Vertex.left i) ≠ f (Vertex.right j))

def requestMatches {C : Type u} (D : List Vertex) (r : {v : Vertex // v ∈ D} → C)
    (f : Vertex → C) (S : List Vertex) : Prop :=
  S.Nodup ∧ ∀ v, v ∈ S → ∃ hv : v ∈ D, f v = r ⟨v,hv⟩

def valid {C : Type u} (L : Vertex → List C) (D : List Vertex)
    (r : {v : Vertex // v ∈ D} → C) : Prop :=
  ∀ v, r v ∈ L v.val

def lower : Prop :=
  ∀ (C : Type u) (L : Vertex → List C), listsOK L →
    ∀ (D : List Vertex), D.Nodup → D ≠ [] →
      ∀ (r : {v : Vertex // v ∈ D} → C), valid L D r →
        ∃ f : Vertex → C, legal L f ∧
          ∃ S : List Vertex, requestMatches D r f S ∧ D.length ≤ 2 * S.length

def witnessLists : Vertex → List (Fin 3) := fun _ => [0,1,2]
def witnessDomain : List Vertex := [Vertex.left 0,Vertex.right 0]
def witnessRequest : {v : Vertex // v ∈ witnessDomain} → Fin 3 := fun _ => 0

def upper : Prop :=
  listsOK witnessLists ∧ witnessDomain.Nodup ∧ witnessDomain.length = 2 ∧
  valid witnessLists witnessDomain witnessRequest ∧
  (∃ f : Vertex → Fin 3, legal witnessLists f ∧
    ∃ S : List Vertex, requestMatches witnessDomain witnessRequest f S ∧ S.length = 1) ∧
  (∀ f : Vertex → Fin 3, legal witnessLists f →
    ∀ S : List Vertex, requestMatches witnessDomain witnessRequest f S → S.length ≤ 1)

def Claim : Prop := lower.{u} ∧ upper

theorem frozenSpelling : Claim.{u} = FlexK34.ExactHalf.{u} := rfl
end K34Expected
