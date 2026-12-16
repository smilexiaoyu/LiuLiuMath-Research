import Mathlib.GroupTheory.PushoutI

/-! A normal-form consequence with NO topology: if one whole factor
already surjects to a faithful amalgam, the opposite factor is precisely
the image of the amalgamating group. -/
namespace RauzyN4.CapturedAmalgam
open Function
set_option autoImplicit false
set_option Elab.async false
universe u v w
variable {ι:Type u}{H:Type v}{G:ι→Type w}[Group H][∀i,Group (G i)]

theorem opposite_map_surjective (φ:∀i,H→*G i)(hφ:∀i,Injective (φ i))
    {i j:ι}(hij:i≠j)(hs:Surjective (Monoid.PushoutI.of (φ:=φ) i)):
    Surjective (φ j):=by
  intro b
  have hb:Monoid.PushoutI.of (φ:=φ) j b∈
      (Monoid.PushoutI.of (φ:=φ) i).range⊓(Monoid.PushoutI.of (φ:=φ) j).range:=
    ⟨hs _,⟨b,rfl⟩⟩
  rw [Monoid.PushoutI.inf_of_range_eq_base_range hφ hij] at hb
  obtain ⟨a,ha⟩:=hb
  refine ⟨a,(Monoid.PushoutI.of_injective hφ j) ?_⟩
  rw [Monoid.PushoutI.of_apply_eq_base,ha]

end RauzyN4.CapturedAmalgam
