import Expected
universe u
theorem wrongStatement : True := True.intro
example : K34Expected.Claim.{u} := wrongStatement
