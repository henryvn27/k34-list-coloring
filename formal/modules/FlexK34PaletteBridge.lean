import FlexK34Candidate

/-!
Private unchecked candidate. Not elaborated or executed.
The imported statement and previous candidate are unchanged.
Classical reasoning is local to constructing a finite naming.
-/
namespace FlexK34.PaletteBridge

open FlexK34 FlexK34.Candidate
universe u v

private theorem here {α : Type u} (a : α) (l : List α) : a ∈ a :: l :=
  List.mem_cons.mpr (Or.inl rfl)

private theorem there {α : Type u} (b : α) {a : α} {l : List α}
    (h : a ∈ l) : a ∈ b :: l :=
  List.mem_cons.mpr (Or.inr h)

private structure Naming {Color : Type u} (xs : List Color) where
  size : Nat
  decode : Fin size → Color
  faithful : ∀ i j, decode i = decode j → i = j
  occurs : ∀ i, decode i ∈ xs
  covers : ∀ c, c ∈ xs → ∃ i, decode i = c

private def frontDecode {Color : Type u} {n : Nat} (x : Color)
    (g : Fin n → Color) (i : Fin (n + 1)) : Color :=
  match i with
  | ⟨0, _⟩ => x
  | ⟨Nat.succ k, hk⟩ => g ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem frontZero {Color : Type u} {n : Nat} (x : Color) (g : Fin n → Color) :
    frontDecode x g 0 = x := rfl

private theorem frontSucc {Color : Type u} {n : Nat} (x : Color) (g : Fin n → Color)
    (i : Fin n) : frontDecode x g i.succ = g i := by
  cases i
  rfl

private theorem frontFaithful {Color : Type u} {n : Nat} (x : Color)
    (g : Fin n → Color) (hg : ∀ i j, g i = g j → i = j)
    (new : ¬ ∃ i, g i = x) :
    ∀ i j, frontDecode x g i = frontDecode x g j → i = j := by
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · intro _
      rfl
    · intro h
      have he : g b = x := by
        simpa only [frontZero, frontSucc] using h.symm
      exact (new ⟨b, he⟩).elim
  · intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · intro h
      have he : g a = x := by
        simpa only [frontZero, frontSucc] using h
      exact (new ⟨a, he⟩).elim
    · intro h
      have he : g a = g b := by
        simpa only [frontSucc] using h
      exact congrArg Fin.succ (hg a b he)

-- Reuse a name if the head occurs in the tail image; otherwise insert it at 0.
private theorem nameList {Color : Type u} (xs : List Color) :
    Nonempty (Naming xs) := by
  classical
  induction xs with
  | nil =>
    refine ⟨{
      size := 0
      decode := fun i => Fin.elim0 i
      faithful := ?_
      occurs := ?_
      covers := ?_
    }⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro c h
      cases h
  | cons x xs ih =>
    obtain ⟨p⟩ := ih
    by_cases old : ∃ i, p.decode i = x
    · refine ⟨{
        size := p.size
        decode := p.decode
        faithful := p.faithful
        occurs := fun i => there x (p.occurs i)
        covers := ?_
      }⟩
      intro c h
      rcases List.mem_cons.mp h with he | ht
      · subst c
        exact old
      · exact p.covers c ht
    · refine ⟨{
        size := p.size + 1
        decode := frontDecode x p.decode
        faithful := frontFaithful x p.decode p.faithful old
        occurs := ?_
        covers := ?_
      }⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [frontZero]
          exact here x xs
        · rw [frontSucc]
          exact there x (p.occurs j)
      · intro c h
        rcases List.mem_cons.mp h with he | ht
        · subst c
          exact ⟨0, frontZero x p.decode⟩
        · obtain ⟨j, hj⟩ := p.covers c ht
          exact ⟨j.succ, (frontSucc x p.decode j).trans hj⟩

private def vertices : List Vertex :=
  [.left 0, .left 1, .left 2, .right 0, .right 1, .right 2, .right 3]

private theorem memVertices (v : Vertex) : v ∈ vertices := by
  cases v with
  | left i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact here _ _
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact there _ (here _ _)
      · refine Fin.cases ?_ (fun z => Fin.elim0 z) k
        exact there _ (there _ (here _ _))
  | right i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact there _ (there _ (there _ (here _ _)))
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact there _ (there _ (there _ (there _ (here _ _))))
      · refine Fin.cases ?_ (fun l => ?_) k
        · exact there _ (there _ (there _ (there _ (there _ (here _ _)))))
        · refine Fin.cases ?_ (fun z => Fin.elim0 z) l
          exact there _ (there _ (there _ (there _ (there _ (there _ (here _ _))))))

private def occurrences {Color : Type u} (L : ListAssignment Color) : List Color :=
  vertices.flatMap L

private theorem memberOccurrence {Color : Type u} (L : ListAssignment Color)
    (v : Vertex) {c : Color} (h : c ∈ L v) : c ∈ occurrences L := by
  change c ∈ vertices.flatMap L
  exact List.mem_flatMap.mpr ⟨v, memVertices v, h⟩

private theorem occurrenceHasList {Color : Type u} {L : ListAssignment Color}
    {c : Color} (h : c ∈ occurrences L) : ∃ v, c ∈ L v := by
  change c ∈ vertices.flatMap L at h
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
  exact ⟨v, hv⟩

private noncomputable def name {Color : Type u} {xs : List Color} (p : Naming xs)
    {c : Color} (h : c ∈ xs) : Fin p.size :=
  Classical.choose (p.covers c h)

private theorem decodeName {Color : Type u} {xs : List Color} (p : Naming xs)
    {c : Color} (h : c ∈ xs) : p.decode (name p h) = c :=
  Classical.choose_spec (p.covers c h)

private noncomputable def encodeList {Color : Type u} {xs : List Color} (p : Naming xs) :
    (l : List Color) → (∀ c, c ∈ l → c ∈ xs) → List (Fin p.size)
  | [], _ => []
  | a :: l, h =>
    name p (h a (here a l)) :: encodeList p l (fun c hc => h c (there a hc))

private theorem decodeList {Color : Type u} {xs : List Color} (p : Naming xs)
    (l : List Color) (h : ∀ c, c ∈ l → c ∈ xs) :
    (encodeList p l h).map p.decode = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change p.decode (name p (h a (here a l))) ::
      (encodeList p l (fun c hc => h c (there a hc))).map p.decode = a :: l
    rw [decodeName]
    exact congrArg (List.cons a) (ih (fun c hc => h c (there a hc)))

private theorem nodupOfMap {α : Type u} {β : Type v} (g : α → β)
    (l : List α) (h : (l.map g).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    change (g a :: l.map g).Nodup at h
    obtain ⟨hnot, hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hl⟩
    intro ha
    exact hnot (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- The view additionally certifies that every available name is a list color. -/
structure UsedPaletteView {Color : Type u} (L : ListAssignment Color)
    (D : List Vertex) (r : Request Color D) where
  view : PaletteView L D r
  used : ∀ i : Fin view.size, ∃ v, view.decode i ∈ L v

theorem existsUsedPaletteView {Color : Type u} (L : ListAssignment Color)
    (hL : ThreeElementLists L) (D : List Vertex) (r : Request Color D)
    (hr : ValidRequest L D r) : Nonempty (UsedPaletteView L D r) := by
  obtain ⟨p⟩ := nameList (occurrences L)
  let codes : ListAssignment (Fin p.size) := fun v =>
    encodeList p (L v) (fun _ h => memberOccurrence L v h)
  let codeRequest : Request (Fin p.size) D := fun v =>
    name p (memberOccurrence L v.val (hr v))
  have lists : ∀ v, (codes v).map p.decode = L v := by
    intro v
    exact decodeList p (L v) (fun _ h => memberOccurrence L v h)
  have requests : ∀ v : {v : Vertex // v ∈ D}, p.decode (codeRequest v) = r v := by
    intro v
    exact decodeName p (memberOccurrence L v.val (hr v))
  have three : ThreeElementLists codes := by
    intro v
    constructor
    · apply nodupOfMap p.decode
      rw [lists v]
      exact (hL v).1
    · have hlen : ((codes v).map p.decode).length = (L v).length :=
        congrArg (fun l : List Color => l.length) (lists v)
      rw [List.length_map] at hlen
      exact hlen.trans (hL v).2
  have valid : ValidRequest codes D codeRequest := by
    intro v
    have hm : r v ∈ (codes v.val).map p.decode := by
      rw [lists v.val]
      exact hr v
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
    have same : i = codeRequest v := p.faithful i _ (he.trans (requests v).symm)
    change codeRequest v ∈ codes v.val
    rw [← same]
    exact hi
  let view : PaletteView L D r := {
    size := p.size
    codes := codes
    codeRequest := codeRequest
    decode := p.decode
    faithful := p.faithful
    lists := lists
    requests := requests
    threeCodes := three
    validCodes := valid
  }
  refine ⟨⟨view, ?_⟩⟩
  intro i
  exact occurrenceHasList (p.occurs i)

/-- Reflects equality of occurrences, independent of their list positions. -/
theorem equalNamesIff {Color : Type u} {L : ListAssignment Color}
    {D : List Vertex} {r : Request Color D} (view : PaletteView L D r)
    (i j : Fin view.size) : i = j ↔ view.decode i = view.decode j :=
  ⟨congrArg view.decode, view.faithful i j⟩

/-- The very same list S is a matched subset before and after decoding. -/
theorem matchedSubsetIff {Color : Type u} {L : ListAssignment Color}
    {D : List Vertex} {r : Request Color D} (view : PaletteView L D r)
    (g : Vertex → Fin view.size) (S : List Vertex) :
    SatisfiedSubset D view.codeRequest g S ↔
      SatisfiedSubset D r (fun v => view.decode (g v)) S := by
  constructor
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro v hv
    obtain ⟨hd, hm⟩ := hs.2 v hv
    exact ⟨hd, (congrArg view.decode hm).trans (view.requests ⟨v, hd⟩)⟩
  · intro hs
    refine ⟨hs.1, ?_⟩
    intro v hv
    obtain ⟨hd, hm⟩ := hs.2 v hv
    exact ⟨hd, view.faithful _ _ (hm.trans (view.requests ⟨v, hd⟩).symm)⟩

theorem hasPaletteViews : HasPaletteViews.{u} := by
  intro Color L hL D _ _ r hr
  obtain ⟨p⟩ := existsUsedPaletteView L hL D r hr
  exact ⟨p.view⟩

/-- Only the finite lower bound remains an explicit mathematical premise here. -/
theorem exactOfFiniteLower (finiteLower : FiniteLower) : ExactHalf.{u} :=
  exactOfFiniteAndViews finiteLower hasPaletteViews

end FlexK34.PaletteBridge
