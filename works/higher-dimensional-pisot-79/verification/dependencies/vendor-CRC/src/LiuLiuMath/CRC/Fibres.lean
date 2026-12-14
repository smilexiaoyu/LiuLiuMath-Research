import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact

/-!
# From a minimal fibre to local coincidence

The inputs isolate the dynamical work. For each open subwindow choose
simultaneous recenterings aimed at one fibre. Inside a sufficiently small
neighbourhood two such recenterings give an exact common subtile.
-/

set_option autoImplicit false
namespace LiuLiuMath.CRC
open Set Filter Topology

variable {X G T : Type*} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace T]
  [CompactSpace X] [FirstCountableTopology X] [T2Space G] {c : ℕ}

/-- Finite displacements cannot tend to zero through nonzero values. -/
theorem exact_of_finite_offsets [T1Space T] {a : T} {u : ℕ → T} {s : Set T}
    (hs : s.Finite) (hu : ∀ n, u n ∈ s) (h : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ n in atTop, u n = a := by
  have hopen := (hs.sdiff (t := {a})).isClosed.isOpen_compl
  have ha : a ∈ (s \ {a})ᶜ := by simp
  filter_upwards [h (hopen.mem_nhds ha)] with n hn
  by_contra he
  exact hn ⟨hu n, he⟩

theorem same_limit (g : X → G) (hg : Continuous g) (a : G)
    (code : {x // g x = a} → Fin c) (hc : Function.Injective code)
    (x : ℕ → Fin (c+1) → X)
    (ht : ∀ i, Tendsto (fun n => g (x n i)) atTop (𝓝 a)) :
    ∃ (i j : Fin (c+1)), i ≠ j ∧ ∃ y : X, ∀ U ∈ 𝓝 y, ∃ n, x n i ∈ U ∧ x n j ∈ U := by
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq x
  have hf (i) : g (z i) = a :=
    tendsto_nhds_unique (hg.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hz i))
      ((ht i).comp hφ.tendsto_atTop)
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => code ⟨z i, hf i⟩) (by simp)
  have he' : z i = z j := congrArg Subtype.val (hc he)
  refine ⟨i,j,hn,z i,?_⟩
  intro U hU
  have hi : ∀ᶠ n in atTop, x (φ n) i ∈ U := (tendsto_pi_nhds.mp hz i) hU
  have hj : ∀ᶠ n in atTop, x (φ n) j ∈ U := (tendsto_pi_nhds.mp hz j) (he' ▸ hU : U ∈ 𝓝 (z j))
  obtain ⟨n, hn₁, hn₂⟩ := (hi.and hj).exists
  exact ⟨φ n, hn₁, hn₂⟩

/-- For each of countably many tuples, O is its common interior, H is the
open set of eventual hits. There is a dense set on which O implies H
simultaneously for every tuple. -/
theorem generic_hits [BaireSpace T] {A : Type*} [Countable A]
    (g : X → G) (hg : Continuous g) (a : G)
    (code : {x // g x = a} → Fin c) (hc : Function.Injective code)
    (O H : A → Set T) (ho : ∀ i, IsOpen (O i)) (hh : ∀ i, IsOpen (H i))
    (recenter : ∀ i V, IsOpen V → V.Nonempty → V ⊆ O i →
      ∃ x : ℕ → Fin (c+1) → X, (∀ j, Tendsto (fun n => g (x n j)) atTop (𝓝 a)) ∧
        ∀ y : X, ∃ U ∈ 𝓝 y, ∀ n j k, j ≠ k → x n j ∈ U → x n k ∈ U → (V ∩ H i).Nonempty) :
    Dense {t | ∀ i, t ∈ O i → t ∈ H i} := by
  let F (i : A) := (closure (O i))ᶜ ∪ H i
  have hF (i) : IsOpen (F i) := isClosed_closure.isOpen_compl.union (hh i)
  have hd (i) : Dense (F i) := by
    apply dense_iff_inter_open.mpr
    intro W hw hn
    obtain ⟨t, ht⟩ := hn
    by_cases h : t ∈ closure (O i)
    · have hne := mem_closure_iff.mp h W hw ht
      obtain ⟨x, hx, hclose⟩ := recenter i (W ∩ O i) (hw.inter (ho i)) hne inter_subset_right
      obtain ⟨j,k,hjk,y,hy⟩ := same_limit g hg a code hc x hx
      obtain ⟨U,hu,hU⟩ := hclose y
      obtain ⟨n,hj,hk⟩ := hy U hu
      obtain ⟨u,hu',hu''⟩ := hU n j k hjk hj hk
      exact ⟨u,hu'.1,Or.inr hu''⟩
    · exact ⟨t,ht,Or.inl h⟩
  apply (dense_iInter_of_isOpen hF hd).mono
  intro t ht i hi
  exact (mem_iInter.mp ht i).resolve_left (not_not.mpr (subset_closure hi))

end LiuLiuMath.CRC
