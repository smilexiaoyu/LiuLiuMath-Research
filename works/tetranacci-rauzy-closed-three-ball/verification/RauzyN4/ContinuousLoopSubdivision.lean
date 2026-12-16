import Mathlib

/-! Exact finite subdivision of an arbitrary continuous path subordinate to
an OPEN cover. Entire closed parameter intervals are retained. Finite samples,
closed-cover membership and prior loop nullhomotopies are not substitutes. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.LoopSubdivision
set_option maxHeartbeats 2000000
abbrev I := unitInterval
variable {X J : Type*} [TopologicalSpace X]

structure CoverSubdivision (f : C(I,X)) (U : J → Set X) where
  time : ℕ → I
  start : time 0=0
  monotone : Monotone time
  length : ℕ
  positive : 0<length
  terminal : ∀ m ≥ length,time m=1
  label : ℕ → J
  covers : ∀ n,∀ t ∈ Icc (time n) (time (n+1)),f t ∈ U (label n)

theorem exists_subdivision (f : C(I,X)) (U : J → Set X)
    (hopen : ∀ j,IsOpen (U j)) (hcover : ∀ t,∃ j,f t ∈ U j) :
    Nonempty (CoverSubdivision f U) := by
  have hc : (univ : Set I) ⊆ ⋃ j,f ⁻¹' U j := by
    intro t _
    obtain ⟨j,hj⟩ := hcover t
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨a,ha,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun j => (hopen j).preimage f.continuous) hc
  choose label hlabel using hs
  exact ⟨⟨a,ha,hm,N+1,by omega,fun m h => hN m (by omega),label,
    fun n t ht => hlabel n ht⟩⟩

/-- The original parameter is retained on every small piece. -/
def intervalPath (a b : I) : Path a b where
  toFun t := ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
        (mul_nonneg t.property.1 b.property.1)
    · have h1 := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
      have h2 := mul_le_mul_of_nonneg_left b.property.2 t.property.1
      nlinarith⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

theorem intervalPath_mem {a b : I} (hab : a≤b) (t : I) : intervalPath a b t ∈ Icc a b := by
  change (a:ℝ) ≤ (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ) ∧
    (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ) ≤ (b:ℝ)
  have h0 := mul_nonneg t.property.1 (sub_nonneg.mpr hab)
  have h1 := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hab)
  constructor <;> nlinarith

def CoverSubdivision.piece {f : C(I,X)} {U : J → Set X}
    (D : CoverSubdivision f U) (n : ℕ) : Path (f (D.time n)) (f (D.time (n+1))) :=
  (intervalPath (D.time n) (D.time (n+1))).map f.continuous

theorem CoverSubdivision.piece_mem {f : C(I,X)} {U : J → Set X}
    (D : CoverSubdivision f U) (n : ℕ) (t : I) : D.piece n t ∈ U (D.label n) :=
  D.covers n _ (intervalPath_mem (D.monotone (Nat.le_succ n)) t)

def concatenateTime (a : ℕ → I) : (n : ℕ) → Path (a 0) (a n)
  | 0 => Path.refl (a 0)
  | n+1 => (concatenateTime a n).trans (intervalPath (a n) (a (n+1)))

def CoverSubdivision.parameter {f : C(I,X)} {U : J → Set X}
    (D : CoverSubdivision f U) : Path (0:I) 1 :=
  (concatenateTime D.time D.length).cast D.start.symm (D.terminal _ le_rfl).symm

/-- The finite concatenation is a genuine endpoint-preserving reparametrization.
This homotopy contains only values of the original path, not invented chords. -/
def CoverSubdivision.reparametrize {x y : X} {p : Path x y} {U : J → Set X}
    (D : CoverSubdivision p.toContinuousMap U) : Path x y :=
  p.reparam D.parameter D.parameter.continuous D.parameter.source D.parameter.target

def CoverSubdivision.original_homotopy {x y : X} {p : Path x y} {U : J → Set X}
    (D : CoverSubdivision p.toContinuousMap U) : p.Homotopy D.reparametrize :=
  Path.Homotopy.reparam p D.parameter D.parameter.continuous D.parameter.source D.parameter.target

theorem CoverSubdivision.shared_endpoint {f : C(I,X)} {U : J → Set X}
    (D : CoverSubdivision f U) (n : ℕ) :
    f (D.time (n+1)) ∈ U (D.label n) ∩ U (D.label (n+1)) :=
  ⟨D.covers n _ ⟨D.monotone (Nat.le_succ n),le_rfl⟩,
    D.covers (n+1) _ ⟨le_rfl,D.monotone (Nat.le_succ (n+1))⟩⟩

end RauzyN4.LoopSubdivision
