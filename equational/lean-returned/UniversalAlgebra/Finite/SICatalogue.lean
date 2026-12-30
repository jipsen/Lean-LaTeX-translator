import UniversalAlgebra.Finite.Subquotients

namespace UniversalAlgebra.Search

open Birkhoff

universe u

variable {S : Nat → (Type u)} {K : UniversalAlgebra.Birkhoff.ClassOf S}

def family (L : List (Table S)) : UniversalAlgebra.Birkhoff.ClassOf S :=
  fun A => ∃ D ∈ L, (Table.alg D) = A

theorem family_finite (L : List (Table S)) : UniversalAlgebra.Birkhoff.FiniteGenerators (family L) := by
  constructor
  · exact ⟨L.map Table.alg,fun _ h => List.mem_map.mpr h⟩
  · rintro _ ⟨D,_,rfl⟩
    exact ⟨D.el.items,D.el.covers⟩

theorem family_rep (fin : UniversalAlgebra.Birkhoff.FiniteGenerators K) : ∃ L : List (Table S), (family L) = K := by
  classical
  obtain ⟨L,h⟩ := fin.1
  let M := (L.filter fun A => decide (K A)).attachWith K
    (fun _ k => of_decide_eq_true (List.mem_filter.mp k).2)
  have ex (i : Subtype K) : Nonempty (Enum i.val.carrier) := by
    obtain ⟨l,k⟩ := fin.2 i.val i.property
    exact ⟨⟨l,k⟩⟩
  let pack := fun i : Subtype K =>
    (⟨i.val,Classical.choice (ex i),Classical.typeDecidableEq _⟩ : Table S)
  refine ⟨M.map pack,?_⟩
  funext A
  apply propext
  constructor
  · rintro ⟨D,k,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact i.property
  · intro e
    have g : (⟨A,e⟩ : Subtype K) ∈ M := (List.mem_attachWith _ _).mpr
      (List.mem_filter.mpr ⟨h _ e,decide_eq_true e⟩)
    exact ⟨_,List.mem_map.mpr ⟨_,g,rfl⟩,rfl⟩

def uniqueIso (c : Checks S) : (List (Table S)) → (List (Table S))
  | [] => []
  | D::L =>
    let M := uniqueIso c L
    if M.any (fun E => @decide _ (D.sameTest E c)) then M else D::M

variable (c : Checks S)

theorem hits (D : Table S) (L : List (Table S)) : ((List.any L (fun E => @decide _ (D.sameTest E c))) = true) ↔ (∃ E ∈ L, Same (Table.alg D) (Table.alg E)) := by
  letI : DecidablePred (fun E : Table S => Same D.alg E.alg) := fun E => D.sameTest E c
  simp [List.any_eq_true]

theorem unique_sound (L : List (Table S)) : (uniqueIso c L) ⊆ L := by
  induction L with
  | nil => exact fun _ e => e
  | cons D L ih =>
    simp only [uniqueIso]
    split
    · exact fun _ e => List.mem_cons_of_mem _ (ih e)
    · exact List.cons_subset_cons _ ih

theorem unique_complete {D : Table S} {L : List (Table S)} (h : D ∈ L) : ∃ E ∈ uniqueIso c L, Same (Table.alg D) (Table.alg E) := by
  induction L with
  | nil => cases h
  | cons B L ih =>
    simp only [uniqueIso]
    rcases List.mem_cons.mp h with rfl|k
    · split
      · exact (hits _ _ _).mp (by assumption)
      · exact ⟨_,List.mem_cons_self,Same.refl _⟩
    · obtain ⟨E,m,e⟩ := ih k
      split
      · exact ⟨E,m,e⟩
      · exact ⟨E,List.mem_cons_of_mem _ m,e⟩

theorem unique_distinct (L : List (Table S)) : List.Pairwise (fun D E => ¬ (Same (Table.alg D) (Table.alg E))) (uniqueIso c L) := by
  induction L with
  | nil => exact .nil
  | cons B L ih =>
    simp only [uniqueIso]
    split
    · exact ih
    · rename_i k
      exact List.pairwise_cons.mpr ⟨fun E h g => k ((hits _ _ _).mpr ⟨E,h,g⟩),ih⟩

def candidates (L : List (Table S)) :=
  List.filter (fun E => Table.isSI E c) (List.flatMap (fun D => Table.sections D c) L)

def catalogue (L : List (Table S)) :=
  uniqueIso c (candidates c L)

structure Catalogue (V : UniversalAlgebra.Variety S) where
  reps : List (Table S)
  valid : ∀ D ∈ reps, UniversalAlgebra.Birkhoff.siPart (UniversalAlgebra.Variety.members V) (Table.alg D)
  complete : ∀ (A : UniversalAlgebra.Birkhoff.Alg S), (UniversalAlgebra.Birkhoff.siPart (UniversalAlgebra.Variety.members V) A) → (∃ D ∈ reps, Same A (Table.alg D))
  distinct : List.Pairwise (fun D E => ¬ (Same (Table.alg D) (Table.alg E))) reps

/-- Jónsson's lemma is used only for completeness. -/
def certified (L : List (Table S)) (cd : UniversalAlgebra.Birkhoff.ClassCD (UniversalAlgebra.Birkhoff.𝕍 (family L))) : Catalogue (UniversalAlgebra.Variety.generate (family L)) where
  reps := catalogue c L
  distinct := unique_distinct c _
  valid D h := by
    obtain ⟨m,t⟩ := List.mem_filter.mp (unique_sound c (candidates c L) h)
    obtain ⟨E,g,k⟩ := List.mem_flatMap.mp m
    exact ⟨(E.sound k).closed (V := Variety.generate (family L))
      (extensive (K := family L) ⟨E,g,rfl⟩),(D.isSI_iff c).mp t⟩
  complete A h := by
    obtain ⟨_,⟨D,g,rfl⟩,l⟩ := hs_iff.mp (finite_jonsson (family_finite L) cd A h)
    obtain ⟨E,k,⟨e⟩⟩ := D.complete c l
    have m : E ∈ candidates c L := List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨D,g,k⟩,(E.isSI_iff c).mpr (SI.of_iso e.symm h.2)⟩
    obtain ⟨F,z,v⟩ := unique_complete c m
    exact ⟨F,z,Same.trans (B := E.alg) ⟨e⟩ v⟩

theorem catalogue_exists (fin : UniversalAlgebra.Birkhoff.FiniteGenerators K) (cd : UniversalAlgebra.Birkhoff.ClassCD (UniversalAlgebra.Birkhoff.𝕍 K)) : Nonempty (Catalogue (UniversalAlgebra.Variety.generate K)) := by
  obtain ⟨L,rfl⟩ := family_rep fin
  exact ⟨certified (oracle S) L cd⟩

namespace Catalogue

variable {V : UniversalAlgebra.Variety S} (C : UniversalAlgebra.Search.Catalogue V)

abbrev Index :=
  Fin (List.length (UniversalAlgebra.Search.Catalogue.reps C))

def atIndex (i : Index C) :=
  UniversalAlgebra.Search.Table.alg (List.get (UniversalAlgebra.Search.Catalogue.reps C) i)

def below (i j : Index C) :=
  UniversalAlgebra.Search.HS (atIndex C i) (atIndex C j)

theorem point (i : Index C) : UniversalAlgebra.Birkhoff.siPart (UniversalAlgebra.Variety.members V) (atIndex C i) :=
  C.valid _ (List.get_mem _ _)

theorem represents {A : UniversalAlgebra.Birkhoff.Alg S} (h : UniversalAlgebra.Birkhoff.siPart (UniversalAlgebra.Variety.members V) A) : ∃ i : Index C, UniversalAlgebra.Search.Same A (atIndex C i) := by
  obtain ⟨D,k,e⟩ := C.complete A h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp k
  exact ⟨i,e⟩

theorem unique {i j : Index C} (e : UniversalAlgebra.Search.Same (atIndex C i) (atIndex C j)) : i = j := by
  have h := List.pairwise_iff_getElem.mp C.distinct
  apply Fin.ext
  apply Classical.byContradiction
  intro ne
  rcases Nat.lt_or_gt_of_ne ne with g|g
  · exact h _ _ i.isLt j.isLt g e
  · exact h _ _ j.isLt i.isLt g e.symm

theorem antisym {i j : Index C} (h : below C i j) (k : below C j i) : i = j :=
  C.unique (HS.antisymm h k ⟨(C.reps.get j).el⟩)

end Catalogue

end UniversalAlgebra.Search
