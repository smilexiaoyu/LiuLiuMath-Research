import RauzyNonball.GeometryGroups
import RauzyNonball.GeometryFacetDimension
import RauzyNonball.Dimension

/-! Stepped geometry and local separation of the original standard Rauzy tile. -/

open scoped Topology

namespace RauzyNonball.Geometry

open Set

/-- Disconnected original sources force two closed sides meeting only outside
the ambient interior, with both interior sides accumulating at the marked point. -/
theorem standard_local_separation {n : ℕ} (hn : 2 ≤ n) (h : ℕ) (x : Plane n)
    (color : (Fin h → Bool) → Bool)
    (cut : ∀ a b, x ∈ depthColumn n h a → x ∈ depthColumn n h b →
      nu (depthCorner n h a - depthCorner n h b) ≤ 1 → color a = color b)
    (both : ∀ c, ∃ a, x ∈ depthColumn n h a ∧ color a = c) :
    x ∈ fullTile n ∧ ∃ N A B : Set (Plane n), IsOpen N ∧ x ∈ N ∧ IsClosed A ∧ IsClosed B ∧
      A ⊆ fullTile n ∧ B ⊆ fullTile n ∧ fullTile n ∩ N ⊆ A ∪ B ∧
      Disjoint (interior (fullTile n) ∩ N) (A ∩ B) ∧
      x ∈ closure (interior A) ∧ x ∈ closure (interior B) := by
  obtain ⟨hN,hxN,sides,cover,boundary⟩ := grouped_original_boundary_absorption hn h x color cut both
  obtain ⟨w,hw,_⟩ := both false
  refine ⟨cylinder_subset_fullTile n (List.ofFn w) hw,sourceNeighborhood n h x,
    sourceSide n h x color false,sourceSide n h x color true,hN,hxN,(sides false).1,(sides true).1,
    (sides false).2.1,(sides true).2.1,cover,?_,(sides false).2.2,(sides true).2.2⟩
  apply Set.disjoint_left.mpr
  rintro y ⟨hy,hnear⟩ hboth
  exact (boundary ⟨hnear,hboth⟩).2 hy

/-- The only hypotheses specific to the marked point are its two-color source
cut and the presence of both colors. All geometric assumptions refer to the
literal standard system and are discharged in this module's imports. -/
theorem nonball_of_standard_source_cut {n : ℕ} (hn : 2 ≤ n) (h : ℕ) (x : Plane n)
    (color : (Fin h → Bool) → Bool)
    (cut : ∀ a b, x ∈ depthColumn n h a → x ∈ depthColumn n h b →
      nu (depthCorner n h a - depthCorner n h b) ≤ 1 → color a = color b)
    (both : ∀ c, ∃ a, x ∈ depthColumn n h a ∧ color a = c) :
    ¬ Nonempty ((closedBallTarget n) ≃ₜ fullTile n) := by
  obtain ⟨hx,N,A,B,hN,hxN,hA,hB,hAK,hBK,hcover,hsep,hxA,hxB⟩ :=
    standard_local_separation hn h x color cut both
  exact Topology.not_homeomorphic_euclideanClosedBall_of_local_separation (n-1)
    (plane_finrank n (by omega)) hx hN hxN hA hB hAK hBK hcover hsep hxA hxB

private def digitsOfWord {w : List Bool} {h : ℕ} (hw : w.length = h) (i : Fin h) : Bool :=
  w[i.val]'(by have := i.isLt; omega)

private theorem ofFn_digitsOfWord {w : List Bool} {h : ℕ} (hw : w.length = h) :
    List.ofFn (digitsOfWord hw) = w := by
  apply List.ext_getElem (by simp [hw])
  intro i hi hi'
  simp [digitsOfWord]

/-- An exhaustive word-list partition with a strict cross-group hinge bound
instantiates the full geometric obstruction directly. -/
theorem nonball_of_source_word_partition {n h : ℕ} (hn : 2 ≤ n) (x : Plane n)
    (left right : List Bool → Prop)
    (exhaust : ∀ w : List Bool, w.length = h → x ∈ cylinder n w → left w ∨ right w)
    (hleft : ∃ w : List Bool, w.length = h ∧ x ∈ cylinder n w ∧ left w)
    (hright : ∃ w : List Bool, w.length = h ∧ x ∈ cylinder n w ∧ right w)
    (separate : ∀ u v : List Bool, left u → right v →
      1 < nu (RauzyNonball.wordState n u - RauzyNonball.wordState n v)) :
    ¬ Nonempty ((closedBallTarget n) ≃ₜ fullTile n) := by
  classical
  let color (a : Fin h → Bool) := decide (¬ left (List.ofFn a))
  apply nonball_of_standard_source_cut hn h x color
  · intro a b ha hb he
    have cross {i j : Fin h → Bool} (hi : left (List.ofFn i)) (hj : ¬ left (List.ofFn j))
        (hy : x ∈ depthColumn n h j) (hh : nu (depthCorner n h i - depthCorner n h j) ≤ 1) : False :=
      (separate _ _ hi ((exhaust _ List.length_ofFn hy).resolve_left hj)).not_ge hh
    by_cases aL : left (List.ofFn a) <;> by_cases bL : left (List.ofFn b)
    · simp [color,aL,bL]
    · exact (cross aL bL hb he).elim
    · exact (cross bL aL ha (by rw [nu_sub_comm]; exact he)).elim
    · simp [color,aL,bL]
  · intro c
    cases c with
    | false =>
      obtain ⟨w,hw,hy,hl⟩ := hleft
      exact ⟨digitsOfWord hw,by simpa [depthColumn,ofFn_digitsOfWord] using hy,
        by simp [color,ofFn_digitsOfWord,hl]⟩
    | true =>
      obtain ⟨w,hw,hy,hr⟩ := hright
      have hw' : ¬ left w := by
        intro hl
        have he := separate w w hl hr
        simp [nu] at he
      exact ⟨digitsOfWord hw,by simpa [depthColumn,ofFn_digitsOfWord] using hy,
        by simp [color,ofFn_digitsOfWord,hw']⟩

#print axioms standard_local_separation
#print axioms nonball_of_standard_source_cut
#print axioms nonball_of_source_word_partition
end RauzyNonball.Geometry
