import RauzyNonball.LowSourcesCertificates
import RauzyNonball.SourcesLow5
import RauzyNonball.ShortFilter

/-! Four short integral interval certificates, independent of floating point.
All four are derived from a uniform bound of nine after 36 shifts. -/
namespace RauzyNonball.LowSources
open Sources

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def cert5 : Certificate := ⟨9, #[
    ⟨[-843,1226,436,441,725], 36, ⟨-1464,968,5⟩⟩,
    ⟨[81,-135,-133,34,263], 37, ⟨-423,396,4⟩⟩,
    ⟨[107,49,-338,-167,-336], 37, ⟨-369,540,3⟩⟩,
    ⟨[-111,102,-17,770,-565], 40, ⟨-954,910,5⟩⟩],
    #[(0,0),(0,3),(2,0),(0,1),(0,2),(0,2),(0,0),(1,0),(0,0),(1,0),
      (0,1),(0,0),(0,0),(0,1),(0,0),(3,0),(3,0),(0,0),(3,0),(1,0),
      (1,0),(0,0),(2,0),(0,1),(0,1),(3,0),(0,1),(1,0),(0,2),(2,0),
      (1,0),(0,0),(2,0),(0,0),(0,1),(1,0),(0,2),(1,0),(0,3),(0,1)]⟩

theorem direction5 : (List.range cert5.probes.size).all
    (fun i => cert5.probes[i]!.valid low5.n)=true := by decide +kernel

theorem coverage5 : coverCheck low5 cert5=true := by decide +kernel

theorem scalar_graph5 {w z} (h : ScalarStream low5.n low5.denominator low5.rows[0]!.v w z)
    (hr : ∀ t, run w t < low5.n) : GraphPath low5.edge 0 w :=
  scalar_graph (c := low5) (e := cert5) h hr (by decide +kernel) (by decide +kernel)
    (pentanacci_tail_bound h)
    (fun i hi => List.all_eq_true.mp direction5 i (List.mem_range.mpr hi)) coverage5 low5_transition_check

#print axioms scalar_graph5
end RauzyNonball.LowSources
