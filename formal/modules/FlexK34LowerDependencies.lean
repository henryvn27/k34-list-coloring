import FlexK34Candidate
import FlexK34LeftPalette

/-!
Private unchecked candidate. No Lean or checker ran.
This file fills the two scaffolding premises; no odd certificate case is supplied.
-/
namespace FlexK34.LowerDependencies

open FlexK34
open FlexK34.Candidate

-- Relabel the larger target so the image of 0 becomes 0.
private def swapZero {k : Nat} (a x : Fin (k + 1)) : Fin (k + 1) :=
  if x = a then 0 else if x = 0 then a else x

private theorem swapZeroInvolutive {k : Nat} (a x : Fin (k + 1)) :
    swapZero a (swapZero a x) = x := by
  by_cases h : x = a
  · subst x
    by_cases ha : a = 0
    · subst a
      simp [swapZero]
    · have h0a : (0 : Fin (k + 1)) ≠ a := fun he => ha he.symm
      simp [swapZero, h0a]
  · by_cases hz : x = 0
    · subst x
      simp [swapZero, h]
    · simp [swapZero, h, hz]

private theorem swapZeroInjective {k : Nat} (a : Fin (k + 1))
    {x y : Fin (k + 1)} (h : swapZero a x = swapZero a y) : x = y :=
  (swapZeroInvolutive a x).symm.trans
    ((congrArg (swapZero a) h).trans (swapZeroInvolutive a y))

private theorem succNeZero {k : Nat} (i : Fin k) : i.succ ≠ 0 := by
  intro h
  have hv : Nat.succ i.val = 0 := by
    simpa using congrArg (fun z : Fin (k + 1) => z.val) h
  exact Nat.succ_ne_zero _ hv

-- The zero branch is impossible; the other branch removes the successor tag.
private def dropZero {k : Nat} (x : Fin (k + 1)) : x ≠ 0 → Fin k :=
  Fin.cases (motive := fun i => i ≠ 0 → Fin k)
    (fun h => (h rfl).elim) (fun j _ => j) x

private theorem dropZeroRecover {k : Nat} (x : Fin (k + 1)) (nz : x ≠ 0) :
    (dropZero x nz).succ = x := by
  revert nz
  refine Fin.cases ?_ (fun j => ?_) x
  · intro h
    exact (h rfl).elim
  · intro h
    simp [dropZero]

private theorem noSuccInto (k : Nat) :
    ¬ (∃ f : Fin (k + 1) → Fin k, ∀ i j, f i = f j → i = j) := by
  induction k with
  | zero =>
    intro h
    obtain ⟨f, _⟩ := h
    exact Fin.elim0 (f 0)
  | succ k ih =>
    intro h
    obtain ⟨f, hf⟩ := h
    let g : Fin (k + 2) → Fin (k + 1) :=
      fun i => swapZero (f 0) (f i)
    have g0 : g 0 = 0 := by
      change swapZero (f 0) (f 0) = 0
      simp [swapZero]
    have hg : ∀ i j, g i = g j → i = j := by
      intro i j he
      exact hf i j (swapZeroInjective (f 0) he)
    have nz (i : Fin (k + 1)) : g i.succ ≠ 0 := by
      intro he
      exact succNeZero i (hg i.succ 0 (he.trans g0.symm))
    let small : Fin (k + 1) → Fin k := fun i => dropZero (g i.succ) (nz i)
    apply ih
    refine ⟨small, ?_⟩
    intro i j he
    have sameValue : g i.succ = g j.succ := by
      calc
        g i.succ = (small i).succ := (dropZeroRecover (g i.succ) (nz i)).symm
        _ = (small j).succ := congrArg Fin.succ he
        _ = g j.succ := dropZeroRecover (g j.succ) (nz j)
    have sameIndex : i.succ = j.succ := hg _ _ sameValue
    have sameNat := congrArg (fun z : Fin (k + 2) => z.val) sameIndex
    change Nat.succ i.val = Nat.succ j.val at sameNat
    exact Fin.ext (Nat.succ.inj sameNat)

/-- Drop-in proof candidate for the five-palette arm's exact premise. -/
theorem noFiveIntoFour : LeftPalette.NoFiveIntoFour :=
  noSuccInto 4

-- Restriction retains the tail order and only changes its membership witness.
def restrictHead {n : Nat} {v : Vertex} {D : List Vertex}
    (r : Request (Fin n) (v :: D)) : Request (Fin n) D :=
  fun w => r ⟨w.val, List.mem_cons.mpr (Or.inr w.property)⟩

theorem restrictHeadValid {n : Nat} {L : ListAssignment (Fin n)}
    {v : Vertex} {D : List Vertex} {r : Request (Fin n) (v :: D)}
    (hr : ValidRequest L (v :: D) r) : ValidRequest L D (restrictHead r) := by
  intro w
  exact hr ⟨w.val, List.mem_cons.mpr (Or.inr w.property)⟩

theorem reattachMatched {n : Nat} {v : Vertex} {D S : List Vertex}
    {r : Request (Fin n) (v :: D)} {f : Vertex → Fin n}
    (hS : SatisfiedSubset D (restrictHead r) f S) :
    SatisfiedSubset (v :: D) r f S := by
  refine ⟨hS.1, ?_⟩
  intro w hw
  obtain ⟨hd, hm⟩ := hS.2 w hw
  exact ⟨List.mem_cons.mpr (Or.inr hd), hm⟩

private theorem twiceSucc (k : Nat) : 2 * (k + 1) = (2 * k + 1) + 1 := by
  rw [Nat.mul_add, Nat.mul_one]

private theorem evenHeadTailLength {v : Vertex} {D : List Vertex} {k : Nat}
    (hEven : (v :: D).length = 2 * (k + 1)) : D.length = 2 * k + 1 :=
  Nat.succ.inj (hEven.trans (twiceSucc k))

private theorem roundBackEven {k s : Nat} (h : 2 * k + 1 ≤ 2 * s) :
    2 * (k + 1) ≤ 2 * s := by
  rcases Nat.lt_or_ge k s with hlt | hge
  · have hks : k + 1 ≤ s := hlt
    exact Nat.mul_le_mul_left 2 hks
  · have hbad : 2 * k + 1 ≤ 2 * k := Nat.le_trans h (Nat.mul_le_mul_left 2 hge)
    exact (Nat.not_succ_le_self (2 * k) hbad).elim

/-- Reattach the dropped request; the coloring and witness list S are unchanged. -/
theorem reattachEvenHead {n : Nat} {L : ListAssignment (Fin n)}
    {v : Vertex} {D : List Vertex} {r : Request (Fin n) (v :: D)}
    {k : Nat} (hEven : (v :: D).length = 2 * (k + 1))
    (sol : ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset D (restrictHead r) f S ∧
        D.length ≤ 2 * S.length) :
    ∃ f : Vertex → Fin n, Proper L f ∧
      ∃ S : List Vertex, SatisfiedSubset (v :: D) r f S ∧
        (v :: D).length ≤ 2 * S.length := by
  obtain ⟨f, hf, S, hS, hcount⟩ := sol
  refine ⟨f, hf, S, reattachMatched hS, ?_⟩
  rw [hEven]
  apply roundBackEven
  rw [← evenHeadTailLength hEven]
  exact hcount

private theorem parity (d : Nat) :
    (∃ k, d = 2 * k + 1) ∨ (∃ k, d = 2 * k) := by
  induction d with
  | zero => exact Or.inr ⟨0, rfl⟩
  | succ d ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k + 1, (congrArg Nat.succ hk).trans (twiceSucc k).symm⟩
    · exact Or.inl ⟨k, congrArg Nat.succ hk⟩

/-- Still unproved: the full finite lower bound restricted to odd domains. -/
def OddFiniteLower : Prop :=
  ∀ (n : Nat) (L : ListAssignment (Fin n)), ThreeElementLists L →
    ∀ (D : List Vertex), D.Nodup → D ≠ [] →
      (∃ k : Nat, D.length = 2 * k + 1) →
      ∀ r : Request (Fin n) D, ValidRequest L D r →
        ∃ f : Vertex → Fin n, Proper L f ∧
          ∃ S : List Vertex, SatisfiedSubset D r f S ∧ D.length ≤ 2 * S.length

theorem finiteLowerOfOdd (odd : OddFiniteLower) : FiniteLower := by
  intro n L hL D hn hne r hr
  rcases parity D.length with hOdd | hEven
  · exact odd n L hL D hn hne hOdd r hr
  · cases D with
    | nil => exact (hne rfl).elim
    | cons v D =>
      obtain ⟨k, hk⟩ := hEven
      cases k with
      | zero =>
        have hbad : Nat.succ D.length = 0 := hk
        cases hbad
      | succ k =>
        have he : (v :: D).length = 2 * (k + 1) := hk
        have ht : D.length = 2 * k + 1 := evenHeadTailLength he
        have htailNonempty : D ≠ [] := by
          intro hnil
          subst D
          have hbad : 0 = Nat.succ (2 * k) := ht
          cases hbad
        have sol := odd n L hL D (List.nodup_cons.mp hn).2 htailNonempty ⟨k, ht⟩
          (restrictHead r) (restrictHeadValid hr)
        exact reattachEvenHead he sol

end FlexK34.LowerDependencies
