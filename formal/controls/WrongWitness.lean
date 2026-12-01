import Expected
open FlexK34
def invalidColoring : Vertex → Fin 3 := fun _ => 0
example : K34Expected.legal K34Expected.witnessLists invalidColoring := by
  constructor
  · intro v
    change (0 : Fin 3) ∈ [0,1,2]
    exact List.mem_cons.mpr (Or.inl rfl)
  · intro i j
    change (0 : Fin 3) ≠ 0
    decide
