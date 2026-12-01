import Expected
import FlexK34Dispatch
universe u
example : K34Expected.Claim.{u} := FlexK34.Dispatch.exactHalf.{u}
example : K34Expected.lower.{u} := (FlexK34.Dispatch.exactHalf.{u}).1
example : K34Expected.upper := (FlexK34.Dispatch.exactHalf.{u}).2
#print axioms FlexK34.Dispatch.exactHalf
#print axioms FlexK34.Dispatch.finiteLower
#print axioms FlexK34.Candidate.upperWitness
#print axioms FlexK34.PaletteBridge.hasPaletteViews
