import Expected
universe u
axiom forbiddenLeaf : K34Expected.Claim.{u}
theorem indirect : K34Expected.Claim.{u} := forbiddenLeaf
theorem forbiddenTop : K34Expected.Claim.{u} := indirect
#print axioms forbiddenTop
