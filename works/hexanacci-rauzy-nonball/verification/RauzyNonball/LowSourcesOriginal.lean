/- Modified from the authors' Apache-2.0 Pentanacci framework: the bounded-source bridge is specialized to order six. -/
import RauzyNonball.LowSourcesComplete
import RauzyNonball.LowSourcesPhysical
import RauzyNonball.Geometry
import RauzyNonball.ModelFixedWord

/-! Exact original-tile interpretation of the finite low-order source certificates.
Every accepted graph path is an actual legal address, and every actual address
is retained. The specialization has no source or geometry assumptions. -/

noncomputable section
namespace RauzyNonball.LowSources
open Sources
set_option maxRecDepth 200000

theorem cylinder_iff_certified_prefix {p : ℕ} (hp : 1 ≤ p) (c : LowCase)
    (hD : c.denominator ≠ 0) (hlen : c.rows[0]!.v.length = p+1)
    (complete : ∀ u : Word,
      (∃ w, (Legal (p+1) w ∧ BoundedCode p c.denominator c.rows[0]!.v w) ∧
        prefixOf w c.cut = u) ↔ u ∈ c.expected)
    (a : Fin c.cut → Bool) :
    codePoint p c.denominator c.rows[0]!.v hlen ∈ cylinder (p+1) (List.ofFn a) ↔
      List.ofFn a ∈ c.expected := by
  constructor
  · rintro ⟨w, ⟨hw, hpre⟩, hx⟩
    exact (complete _).mp ⟨w, ⟨hw, (boundedCode_iff_actual_address hp
      c.denominator hD _ hlen w).mpr hx⟩, (hasPrefix_ofFn_iff a w).mp hpre⟩
  · intro hu
    obtain ⟨w, ⟨hw, hb⟩, he⟩ := (complete _).mpr hu
    exact ⟨w, ⟨hw, (hasPrefix_ofFn_iff a w).mpr he⟩,
      (boundedCode_iff_actual_address hp c.denominator hD _ hlen w).mp hb⟩

/-- Generic assembly of a complete low-source certificate with the proved
standard-tile geometry. All premises below are decidable finite certificates
or exact source classifications, and are discharged for each order below. -/
theorem nonball_of_low_certificate {p : ℕ} (hp : 1 ≤ p) (c : LowCase)
    (hn : c.n = p+1) (hD : c.denominator ≠ 0) (hlen : c.rows[0]!.v.length = p+1)
    (complete : ∀ u : Word,
      (∃ w, (Legal (p+1) w ∧ BoundedCode p c.denominator c.rows[0]!.v w) ∧
        prefixOf w c.cut = u) ↔ u ∈ c.expected)
    (cut : SignedCut c)
    (both : ∀ b : Bool, ∃ u ∈ c.expected, u.headD false = b) :
    ¬ Nonempty ((closedBallTarget (p+1)) ≃ₜ fullTile (p+1)) := by
  let x := codePoint p c.denominator c.rows[0]!.v hlen
  let color := fun a : Fin c.cut → Bool => (List.ofFn a).headD false
  have hc (a : Fin c.cut → Bool) :
      x ∈ Geometry.depthColumn (p+1) c.cut a ↔ List.ofFn a ∈ c.expected :=
    cylinder_iff_certified_prefix hp c hD hlen complete a
  apply Geometry.nonball_of_standard_source_cut (by omega) c.cut x color
  · intro a b ha hb hab
    apply cut _ ((hc a).mp ha) _ ((hc b).mp hb)
    change nu (RauzyNonball.wordState c.n (List.ofFn a) -
      RauzyNonball.wordState c.n (List.ofFn b)) ≤ 1
    rw [hn]
    exact hab
  · intro b
    obtain ⟨u, hu, hb⟩ := both b
    obtain ⟨w, _, he⟩ := (complete u).mpr hu
    let a : Fin c.cut → Bool := fun i => w i.val
    have he' : List.ofFn a = u := he
    refine ⟨a, (hc a).mpr ?_, ?_⟩
    · rw [he']; exact hu
    · change (List.ofFn a).headD false = b
      rw [he']; exact hb

theorem original_nonball6 :
    ¬ Nonempty ((closedBallTarget 6) ≃ₜ fullTile 6) :=
  nonball_of_low_certificate (p := 5) (by omega) low6 rfl (by decide +kernel) (by decide +kernel)
    bounded_prefix6 cut6 both6

#print axioms original_nonball6
#print axioms cylinder_iff_certified_prefix
end RauzyNonball.LowSources
