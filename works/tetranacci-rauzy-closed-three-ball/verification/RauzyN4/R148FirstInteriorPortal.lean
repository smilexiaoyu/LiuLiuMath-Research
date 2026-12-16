import RauzyN4.R148EqualityTailRealization
import RauzyN4.OriginalStoppingCylinders
import RauzyN4.OriginalContextCandidateGeometry
import RauzyN4.OriginalStoppingPortalMerging

/-!
  A staging bridge for the first frozen R148-J portal certificate.

  The literal route is the first record of `tree_edge_routes.jsonl`: its
  equality-state trace is

      62 -11-> 63 -01-> 60 -00-> 55 -00-> 43
        -00-> 25 -10-> 122 -01-> 56 -00-> 43.

  The left word is `10000100`, while the right word is `11000010`; the
  first complete stopping words are consequently `10` and `110`, i.e.
  `word [1]` and `word [2]` for `Coloured.Colour = Fin 4`.

  This file deliberately uses only the literal, kernel-checkable route and
  the already-proved empty-observer theorem.  It makes no universal claim
  about the other exported routes.
-/
noncomputable section
open Set
namespace RauzyN4.R148FirstInteriorPortal
open RauzyN4.OriginalStopping
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148EqualityTailData
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The paired word from the first literal frozen route. -/
def firstRouteWord : PairWord :=
  [(true,true), (false,true), (false,false), (false,false),
   (false,false), (true,false), (false,true), (false,false)]

/-- The diagonal word formed from the left coordinate of the route. -/
def firstDiagonalWord : PairWord :=
  [(true,true), (false,false), (false,false), (false,false),
   (false,false), (true,true), (false,false), (false,false)]

/-- Every edge of the first frozen route is checked by the finite state
    definitions in `R148EqualityTailData`, rather than by a route hash. -/
theorem first_route_trace :
    Trace zeroStateId firstRouteWord (43 : Fin 128) := by
  unfold firstRouteWord
  refine Trace.cons (i := (62 : Fin 128)) (k := (63 : Fin 128))
    (a := (true,true)) ?_ ?_
  · decide +kernel
  · refine Trace.cons (i := (63 : Fin 128)) (k := (60 : Fin 128))
      (a := (false,true)) ?_ ?_
    · decide +kernel
    · refine Trace.cons (i := (60 : Fin 128)) (k := (55 : Fin 128))
        (a := (false,false)) ?_ ?_
      · decide +kernel
      · refine Trace.cons (i := (55 : Fin 128)) (k := (43 : Fin 128))
          (a := (false,false)) ?_ ?_
        · decide +kernel
        · refine Trace.cons (i := (43 : Fin 128)) (k := (25 : Fin 128))
            (a := (false,false)) ?_ ?_
          · decide +kernel
          · refine Trace.cons (i := (25 : Fin 128)) (k := (122 : Fin 128))
              (a := (true,false)) ?_ ?_
            · decide +kernel
            · refine Trace.cons (i := (122 : Fin 128)) (k := (56 : Fin 128))
                (a := (false,true)) ?_ ?_
              · decide +kernel
              · refine Trace.cons (i := (56 : Fin 128)) (k := (43 : Fin 128))
                  (a := (false,false)) ?_ ?_
                · decide +kernel
                · exact Trace.nil _

theorem first_route_full_addresses :
    Admissible (prefixLeft firstRouteWord (tailDigitL (43 : Fin 128))) ∧
      Admissible (prefixRight firstRouteWord (tailDigitR (43 : Fin 128))) ∧
      originalCode (prefixRight firstRouteWord (tailDigitR (43 : Fin 128))) =
        originalCode (prefixLeft firstRouteWord (tailDigitL (43 : Fin 128))) :=
  zero_initial_trace_realizes_same_point first_route_trace

theorem first_diagonal_checked : DiagonalWord firstDiagonalWord := by
  decide +kernel

theorem first_diagonal_observer_empty :
    observe 0 eighteenShifts firstDiagonalWord = ∅ := by
  decide +kernel

/-- Generic part of the bridge: an empty diagonal observer puts the whole
    coded tail in the relative interior.  The source is an actual legal
    infinite tail, not a finite path-counting surrogate. -/
theorem empty_diagonal_tail_interior
    (w : PairWord) (hw : DiagonalWord w)
    (hO : observe 0 eighteenShifts w = ∅)
    (d : Digits) (hd : Admissible d) :
    (⟨originalCode (prefixRight w d), originalCode_mem_plane _⟩ : stablePlane)
        ∈ interior (planeTranslate 0) := by
  apply planeCylinder_subset_interior w hw hO
  change originalCode (prefixRight w d) ∈ affineWord w '' originalTile
  refine ⟨originalCode d, ⟨d,hd,rfl⟩, ?_⟩
  exact affineWord_code w d

theorem first_left_diagonal_prefix :
    prefixRight firstDiagonalWord (tailDigitL (43 : Fin 128)) =
      prefixLeft firstRouteWord (tailDigitL (43 : Fin 128)) := by
  simp [firstDiagonalWord, firstRouteWord, prefixLeft, prefixRight]

theorem first_route_has_interior_portal :
    ∃ x : stablePlane,
      x ∈
        (planeCell [(1 : Coloured.Colour)] ∩
          planeCell [(2 : Coloured.Colour)]) ∩
          interior (planeTranslate 0) := by
  let dL : Digits := tailDigitL (43 : Fin 128)
  let dR : Digits := tailDigitR (43 : Fin 128)
  let fullL : Digits := prefixLeft firstRouteWord dL
  let fullR : Digits := prefixRight firstRouteWord dR
  have hroute := first_route_full_addresses
  have hfullL : Admissible fullL := by
    simpa [fullL, dL] using hroute.1
  have hfullR : Admissible fullR := by
    simpa [fullR, dR] using hroute.2.1
  have hcode : originalCode fullR = originalCode fullL := by
    simpa [fullL, fullR, dL, dR] using hroute.2.2
  have htileL : originalCode fullL ∈ originalTile :=
    ⟨fullL, hfullL, rfl⟩
  let x : stablePlane :=
    ⟨originalCode fullL, originalTile_subset_plane htileL⟩
  have hL :
      prefixRight (word [(1 : Coloured.Colour)]) (drop 2 fullL) = fullL := by
    change prefixRight [(true,true),(false,false)] (drop 2 fullL) = fullL
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => simp only [prefixRight, cons_succ, drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hR :
      prefixRight (word [(2 : Coloured.Colour)]) (drop 3 fullR) = fullR := by
    change prefixRight [(true,true),(true,true),(false,false)]
      (drop 3 fullR) = fullR
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n => simp only [prefixRight, cons_succ, drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hx₁ : x ∈ planeCell [(1 : Coloured.Colour)] := by
    change (x : R4) ∈ cylinder [(1 : Coloured.Colour)]
    refine ⟨drop 2 fullL, ?_, ?_⟩
    · simpa [hL] using hfullL
    · simpa [x, hL] 
  have hx₂ : x ∈ planeCell [(2 : Coloured.Colour)] := by
    change (x : R4) ∈ cylinder [(2 : Coloured.Colour)]
    refine ⟨drop 3 fullR, ?_, ?_⟩
    · simpa [hR] using hfullR
    · simpa [x, hR] using hcode
  have hz :
      (⟨originalCode (prefixRight firstDiagonalWord dL),
        originalCode_mem_plane _⟩ : stablePlane)
        ∈ interior (planeTranslate 0) :=
    empty_diagonal_tail_interior firstDiagonalWord
      first_diagonal_checked first_diagonal_observer_empty dL
      (tail_left_admissible (43 : Fin 128))
  have hxz : x =
      (⟨originalCode (prefixRight firstDiagonalWord dL),
        originalCode_mem_plane _⟩ : stablePlane) := by
    apply Subtype.ext
    simpa [x, fullL, dL] using
      (congrArg originalCode first_left_diagonal_prefix).symm
  have hxi : x ∈ interior (planeTranslate 0) := by
    rw [hxz]
    exact hz
  exact ⟨x, ⟨⟨hx₁,hx₂⟩,hxi⟩⟩

/- The same witness in the interface consumed by the finite portal-route
   merger.  This is a concrete `realInteriorPortal`, not a graph edge count. -/
theorem first_route_real_interior_portal :
    realInteriorPortal [(1 : Coloured.Colour)] [(2 : Coloured.Colour)] :=
  first_route_has_interior_portal

end RauzyN4.R148FirstInteriorPortal
